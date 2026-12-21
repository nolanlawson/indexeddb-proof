// META: title=IndexedDB: commit() with a request that fails
// META: global=window,worker
// META: script=resources/support.js
'use strict';

// Note in "commit()": "The transaction will abort if a pending request fails".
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

indexeddb_test(setup, (t, db) => {
  const tx = db.transaction('store', 'readwrite'), store = tx.objectStore('store');
  outcome(t, db, tx, (type, keys) => {
    assert_equals(type, 'abort'); assert_array_equals(keys, [1], 'nothing should be written');
  });
  store.put('a', 2).onsuccess = () => { store.add('duplicate', 1); tx.commit(); };
}, 'commit() is called in a success handler, after the request that fails');

indexeddb_test(setup, (t, db) => {
  const tx = db.transaction('store', 'readwrite'), store = tx.objectStore('store');
  outcome(t, db, tx, (type) => {
    assert_equals(type, 'abort'); assert_equals(tx.error?.name, 'ConstraintError');
  });
  store.add('duplicate', 1); tx.commit();
}, 'transaction.error is the error of the request that failed');

indexeddb_test(setup, (t, db) => {
  const tx = db.transaction('store', 'readwrite'), store = tx.objectStore('store');
  outcome(t, db, tx, (type) => {
    assert_equals(type, 'abort'); assert_equals(tx.error?.name, 'ConstraintError');
  });
  store.add('duplicate', 1).onerror = (e) => e.preventDefault(); tx.commit();
}, 'transaction.error is the error of the request that failed, also after preventDefault()');
