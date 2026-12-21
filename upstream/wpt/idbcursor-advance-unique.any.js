// META: title=IndexedDB: IDBCursor.advance() with unique directions
// META: global=window,worker
// META: script=resources/support.js
'use strict';

// "Iterate a cursor" runs its find step `count` times. For the unique directions, each of those steps
// moves to a new key, so records that share a key count once.
const records = [[1, 1], [2, 2], [3, 2], [4, 3], [5, 3], [6, 4]];  // [primary key, index key]
for (const method of ['openCursor', 'openKeyCursor']) {
  for (const [direction, count, expected] of [
      ['nextunique', 2, [[1, 1], [3, 4]]], ['nextunique', 3, [[1, 1], [4, 6]]],
      ['prevunique', 2, [[4, 6], [2, 2]]], ['prevunique', 3, [[4, 6], [1, 1]]],
      ['next', 2, [[1, 1], [2, 3], [3, 5]]]]) {
    indexeddb_test(
        (t, db) => {
          const store = db.createObjectStore('store', {keyPath: 'id'});
          store.createIndex('index', 'k');
          for (const [id, k] of records) store.put({id, k});
        },
        (t, db) => {
          const seen = [];
          const request = db.transaction('store').objectStore('store').index('index')[method](null, direction);
          request.onerror = t.unreached_func('cursor should not fail');
          request.onsuccess = t.step_func(() => {
            const cursor = request.result;
            if (!cursor) {
              assert_array_equals(seen.map(String), expected.map(String));
              t.done();
              return;
            }
            seen.push([cursor.key, cursor.primaryKey]);
            cursor.advance(count);
          });
        },
        `${method}(), ${direction}: advance(${count}) counts each index key once`);
  }
}
