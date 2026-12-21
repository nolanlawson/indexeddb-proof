// Loads the compiled Lean engine into Node. Follows research/lean-spike/addon.c.
//   call(Uint8Array) -> ArrayBuffer    one command for `idb_call` in lean/Engine.lean, and its answer
//   checkpoint()                       drains the microtask queue, as HTML does after every event listener
// Node itself only drains it after a whole task. The state is one per process, so load this on one thread only.
#include <lean/lean.h>
#include <node_api.h>
#include <v8.h>
#include <cstring>
extern "C" {
void lean_initialize_runtime_module(void);
lean_object *INIT_FN(uint8_t builtin);
lean_object *idb_call(lean_object *bytes);
}

static napi_value Call(napi_env env, napi_callback_info info) {
  size_t argc = 1, n; napi_value arg, out; void *data;
  napi_get_cb_info(env, info, &argc, &arg, nullptr, nullptr);
  if (argc < 1 || napi_get_typedarray_info(env, arg, nullptr, &n, &data, nullptr, nullptr) != napi_ok) {
    napi_throw_type_error(env, nullptr, "call(Uint8Array)"); return nullptr;
  }
  lean_object *bytes = lean_alloc_sarray(1, n, n);
  if (n) memcpy(lean_sarray_cptr(bytes), data, n);
  lean_object *answer = idb_call(bytes);
  size_t size = lean_sarray_size(answer);
  napi_create_arraybuffer(env, size, &data, &out);
  memcpy(data, lean_sarray_cptr(answer), size);
  lean_dec_ref(answer);
  return out;
}

static napi_value Checkpoint(napi_env, napi_callback_info) {
  v8::MicrotasksScope::PerformCheckpoint(v8::Isolate::GetCurrent());
  return nullptr;
}

NAPI_MODULE_INIT() {
  lean_initialize_runtime_module();
  lean_object *res = INIT_FN(1);
  if (!lean_io_result_is_ok(res)) { napi_throw_error(env, nullptr, "Lean failed to initialize"); return nullptr; }
  lean_dec_ref(res); lean_io_mark_end_initialization();
  napi_value fn;
  napi_create_function(env, "call", NAPI_AUTO_LENGTH, Call, nullptr, &fn);
  napi_set_named_property(env, exports, "call", fn);
  napi_create_function(env, "checkpoint", NAPI_AUTO_LENGTH, Checkpoint, nullptr, &fn);
  napi_set_named_property(env, exports, "checkpoint", fn);
  return exports;
}
