"""Self-imposed limits: idle priority, CPU 0 only, 512 MiB, per-process CPU cap (Windows job object)."""
import ctypes, ctypes.wintypes as wt, os, sys, time
CPU_SECONDS = int(os.environ.get("Q048_CPU_SECONDS", "40"))
k32 = ctypes.WinDLL("kernel32", use_last_error=True)
class IO(ctypes.Structure):
    _fields_ = [(n, ctypes.c_ulonglong) for n in ("r","w","o","rt","wt","ot")]
class BASIC(ctypes.Structure):
    _fields_ = [("PerProcessUserTimeLimit", ctypes.c_longlong), ("PerJobUserTimeLimit", ctypes.c_longlong),
                ("LimitFlags", wt.DWORD), ("MinimumWorkingSetSize", ctypes.c_size_t),
                ("MaximumWorkingSetSize", ctypes.c_size_t), ("ActiveProcessLimit", wt.DWORD),
                ("Affinity", ctypes.c_size_t), ("PriorityClass", wt.DWORD), ("SchedulingClass", wt.DWORD)]
class EXT(ctypes.Structure):
    _fields_ = [("Basic", BASIC), ("Io", IO), ("ProcessMemoryLimit", ctypes.c_size_t),
                ("JobMemoryLimit", ctypes.c_size_t), ("PeakProcessMemoryUsed", ctypes.c_size_t),
                ("PeakJobMemoryUsed", ctypes.c_size_t)]
k32.CreateJobObjectW.restype = wt.HANDLE
k32.GetCurrentProcess.restype = wt.HANDLE
k32.AssignProcessToJobObject.argtypes = [wt.HANDLE, wt.HANDLE]
k32.SetInformationJobObject.argtypes = [wt.HANDLE, ctypes.c_int, ctypes.c_void_p, wt.DWORD]
job = k32.CreateJobObjectW(None, None)
e = EXT()
e.Basic.LimitFlags = 0x2 | 0x10 | 0x20 | 0x100   # PROCESS_TIME | AFFINITY | PRIORITY_CLASS | PROCESS_MEMORY
e.Basic.PerProcessUserTimeLimit = CPU_SECONDS * 10_000_000
e.Basic.Affinity = 1
e.Basic.PriorityClass = 0x40                       # IDLE_PRIORITY_CLASS
e.ProcessMemoryLimit = 512 * 1024 * 1024
assert k32.SetInformationJobObject(job, 9, ctypes.byref(e), ctypes.sizeof(e)), ctypes.get_last_error()
assert k32.AssignProcessToJobObject(job, k32.GetCurrentProcess()), ctypes.get_last_error()
def report():
    t = os.times()
    print(f"[limits] idle/CPU0/512MiB/{CPU_SECONDS}s cap; used user={t.user:.2f}s sys={t.system:.2f}s", file=sys.stderr)
import atexit; atexit.register(report)
