// META: title=IndexedDB: commit() just after a request failed
// META: global=window,worker
// META: script=resources/support.js
'use strict';

// Needs a change to the spec: the steps allow both endings here, if the request failed before commit() and its error
// event has not fired yet. Agreed in https://github.com/w3c/IndexedDB/pull/242#issuecomment-446421869.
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
  store.put('a', 2).onsuccess = () => { store.add('duplicate', 1); tx.commit(); };
}, 'commit() is called in a success handler, after the request that fails');
