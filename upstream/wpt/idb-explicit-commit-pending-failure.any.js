// META: title=IndexedDB: commit() with a request that fails
// META: global=window,worker
// META: script=resources/support.js
'use strict';

// The transaction has not started when commit() is called, so the failure always comes later: the steps abort.
const setup = (t, db) => { db.createObjectStore('store').put('original', 1); };
const outcome = (t, db, tx, check) => {
  const ended = (type) => t.step_func(() => {
    const request = db.transaction('store').objectStore('store').getAllKeys();
    request.onsuccess = t.step_func_done(() => check(type, request.result));
  });
  tx.oncomplete = ended('complete'); tx.onabort = ended('abort');
};

indexeddb_test(setup, (t, db) => {
  const tx = db.transaction('store', 'readwrite'), store = tx.objectStore('store');
  outcome(t, db, tx, (type, keys) => {
    assert_equals(type, 'abort'); assert_array_equals(keys, [1], 'nothing should be written');
  });
  store.put('a', 2); store.add('duplicate', 1); store.put('b', 3); tx.commit();
}, 'The failed request is not the last one');
