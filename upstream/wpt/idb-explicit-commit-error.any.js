// META: title=IndexedDB: transaction.error after commit()
// META: global=window,worker
// META: script=resources/support.js
'use strict';

// The second test needs the fix for https://github.com/w3c/IndexedDB/issues/489. The note on commit() has the intent:
// "calling preventDefault() will not prevent the transaction from aborting".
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
