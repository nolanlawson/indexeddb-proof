// Loads the compiled Lean code into Node: run(fixed, Uint8Array of moves) -> 0 pending, 1 complete, 2 aborted.
#include <node_api.h>
#include <lean/lean.h>
#include <string.h>
extern void lean_initialize_runtime_module(void);
extern lean_object *INIT_FN(uint8_t builtin);
extern uint8_t idb_run(uint8_t fixed, lean_object *moves);

static napi_value Run(napi_env env, napi_callback_info info) {
  size_t argc = 2, n; napi_value argv[2], out; bool fixed; void *data;
  napi_get_cb_info(env, info, &argc, argv, NULL, NULL);
  if (argc < 2 || napi_get_value_bool(env, argv[0], &fixed) != napi_ok ||
      napi_get_typedarray_info(env, argv[1], NULL, &n, &data, NULL, NULL) != napi_ok) {
    napi_throw_type_error(env, NULL, "run(boolean, Uint8Array)"); return NULL;
  }
  lean_object *bytes = lean_alloc_sarray(1, n, n);
  if (n) memcpy(lean_sarray_cptr(bytes), data, n);
  napi_create_uint32(env, idb_run(fixed, bytes), &out);
  return out;
}
NAPI_MODULE_INIT() {
  lean_initialize_runtime_module();
  lean_object *res = INIT_FN(1);
  if (!lean_io_result_is_ok(res)) { napi_throw_error(env, NULL, "Lean failed to initialize"); return NULL; }
  lean_dec_ref(res); lean_io_mark_end_initialization();
  napi_value fn; napi_create_function(env, "run", NAPI_AUTO_LENGTH, Run, NULL, &fn);
  napi_set_named_property(env, exports, "run", fn);
  return exports;
}
