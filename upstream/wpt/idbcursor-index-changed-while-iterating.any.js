// META: title=IndexedDB: index cursors when the store changes during iteration
// META: global=window,worker
// META: script=resources/support.js
'use strict';

// A cursor only moves forward from its position. A change made during the iteration must not
// make it return records that it has already returned.
const records = [[1, 1], [2, 1], [3, 2], [4, 3], [5, 4]];  // [primary key, index key]
for (const [direction, first, expected] of [
    ['next', 1, '1,1 1,2 2,3 3,4 4,5'], ['nextunique', 1, '1,1 2,3 3,4 4,5'],
    ['prev', 5, '4,5 3,4 2,3 1,2 1,1'], ['prevunique', 5, '4,5 3,4 2,3 1,1']]) {
  indexeddb_test(
      (t, db) => {
        const store = db.createObjectStore('store', {keyPath: 'id'});
        store.createIndex('index', 'k');
        // For the "prev" directions, the first key visited needs a second record too.
        const extra = first === 5 ? [[0, 4]] : [];
        for (const [id, k] of [...records, ...extra]) store.put({id, k});
      },
      (t, db) => {
        const seen = [];
        const store = db.transaction('store', 'readwrite').objectStore('store');
        const request = store.index('index').openCursor(null, direction);
        request.onerror = t.unreached_func('cursor should not fail');
        request.onsuccess = t.step_func(() => {
          const cursor = request.result;
          if (!cursor || seen.length > 20) {
            const want = direction === 'prev' ? expected.replace('4,5 ', '4,5 4,0 ')
                       : direction === 'prevunique' ? expected.replace('4,5', '4,0') : expected;
            assert_equals(seen.join(' '), want);
            t.done();
            return;
          }
          seen.push([cursor.key, cursor.primaryKey]);
          if (seen.length === 1) cursor.update({...cursor.value, changed: true});  // Same keys.
          cursor.continue();
        });
      },
      `${direction}: one update() does not make later steps return earlier records`);
}
