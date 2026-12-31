// MIT License, see LICENSE
// Constants of the Linux C library with the headers that give them (made by comparing them with those of gcc and glibc),
// and the macros of sys/queue.h

#pragma once
#include "support/containers.h"

namespace Ftl {

// Sorted. Bit n of `groups` is for c_constants[n]
inline constexpr struct { StringView name; u32 groups; } c_constant_headers[] = {
    {"aio.h", 0x8000}, {"aliases.h", 0x8000}, {"ar.h", 0x4000}, {"argp.h", 0x310E}, {"argz.h", 0x100},
    {"arpa/inet.h", 0x8001}, {"arpa/nameser.h", 0xA00E}, {"cerrno", 0x100}, {"climits", 0xE}, {"csignal", 0x2000},
    {"cstdio", 0x3000}, {"cstdlib", 0x8000}, {"dirent.h", 0x6}, {"envz.h", 0x100}, {"errno.h", 0x100},
    {"fcntl.h", 0x800}, {"fts.h", 0x8000}, {"ftw.h", 0x8400}, {"ifaddrs.h", 0x8001}, {"lastlog.h", 0x8000},
    {"limits.h", 0xE}, {"link.h", 0x8000}, {"linux/if.h", 0x8001}, {"linux/limits.h", 0x4}, {"malloc.h", 0x3000},
    {"mqueue.h", 0x8800}, {"net/ethernet.h", 0x8000}, {"net/if.h", 0x8001}, {"net/if_arp.h", 0x8001},
    {"net/route.h", 0x8001}, {"netdb.h", 0x8001}, {"netinet/ether.h", 0x8001}, {"netinet/icmp6.h", 0x8001},
    {"netinet/if_ether.h", 0x8001}, {"netinet/in.h", 0x8001}, {"netinet/in_systm.h", 0x8000},
    {"netinet/ip.h", 0x8001}, {"netinet/ip6.h", 0x8001}, {"netinet/ip_icmp.h", 0x8001}, {"netinet/tcp.h", 0x8001},
    {"netinet/udp.h", 0x8000}, {"nss.h", 0x8000}, {"proc_service.h", 0x8000}, {"pty.h", 0x40}, {"re_comp.h", 0x8200},
    {"regex.h", 0x8200}, {"resolv.h", 0xB00F}, {"semaphore.h", 0x8000}, {"sgtty.h", 0x40}, {"signal.h", 0x2000},
    {"spawn.h", 0x8000}, {"stdio.h", 0x3000}, {"stdio_ext.h", 0x3000}, {"stdlib.h", 0x8000}, {"sys/acct.h", 0x8000},
    {"sys/dir.h", 0x6}, {"sys/epoll.h", 0x8000}, {"sys/errno.h", 0x100}, {"sys/fcntl.h", 0x800},
    {"sys/file.h", 0x800}, {"sys/fsuid.h", 0x8000}, {"sys/gmon.h", 0x8000}, {"sys/ioctl.h", 0x40},
    {"sys/mman.h", 0x80}, {"sys/mount.h", 0x840}, {"sys/mtio.h", 0x8040}, {"sys/param.h", 0xA00E},
    {"sys/pidfd.h", 0x800}, {"sys/procfs.h", 0x8000}, {"sys/quota.h", 0x8000}, {"sys/random.h", 0x8000},
    {"sys/resource.h", 0x10}, {"sys/select.h", 0x8000}, {"sys/sem.h", 0x8000}, {"sys/sendfile.h", 0x8000},
    {"sys/signal.h", 0x2000}, {"sys/socket.h", 0x8001}, {"sys/stat.h", 0x400}, {"sys/time.h", 0x8000},
    {"sys/timex.h", 0x8000}, {"sys/types.h", 0x8000}, {"sys/uio.h", 0x8020}, {"sys/unistd.h", 0x2000},
    {"sys/wait.h", 0x2000}, {"sys/xattr.h", 0x8000}, {"termio.h", 0x40}, {"unistd.h", 0x2000}, {"utmp.h", 0x8000},
    {"utmpx.h", 0x8000}, {"values.h", 0x1000E}, {"wait.h", 0x2000},
};
inline constexpr const char* c_constants[] = {
    "MSG_ERRQUEUE 8192\nMSG_WAITFORONE 65536\nMSG_FASTOPEN 536870912\nMSG_BATCH 262144\nMSG_CONFIRM 2048\n"
    "MSG_FIN 512\nMSG_PROXY 16\nMSG_RST 4096\nMSG_SYN 1024\nSO_TIMESTAMPING 37\nSO_TIMESTAMPNS 35\nSO_PEERSEC 31\n"
    "SO_ATTACH_FILTER 26\nSO_DETACH_FILTER 27\nSO_LOCK_FILTER 44\nSO_ATTACH_BPF 50\nSO_ATTACH_REUSEPORT_CBPF 51\n"
    "SO_ATTACH_REUSEPORT_EBPF 52\nSO_RXQ_OVFL 40\nSO_WIFI_STATUS 41\nSO_PEEK_OFF 42\nSO_NOFCS 43\n"
    "SO_SELECT_ERR_QUEUE 45\nSO_BPF_EXTENSIONS 48\nSO_MAX_PACING_RATE 47\nSO_COOKIE 57\nSO_TXTIME 61\n"
    "SO_BINDTOIFINDEX 62\nSCM_TIMESTAMP 29\nSCM_TIMESTAMPNS 35\nSCM_TIMESTAMPING 37\nSOL_RAW 255\nSOL_NETLINK 270\n"
    "SOL_PACKET 263\nSOL_TLS 282\n",
    "HOST_NAME_MAX 64\nLOGIN_NAME_MAX 256\nTTY_NAME_MAX 32\nPTHREAD_KEYS_MAX 1024\nDELAYTIMER_MAX 2147483647\n"
    "_POSIX_PATH_MAX 256\n_POSIX_NAME_MAX 14\n_POSIX_OPEN_MAX 20\n_POSIX_CHILD_MAX 25\n_POSIX_SSIZE_MAX 32767\n"
    "_POSIX_HOST_NAME_MAX 255\n_POSIX_LOGIN_NAME_MAX 9\n_POSIX_SEM_VALUE_MAX 32767\n_POSIX_SEM_NSEMS_MAX 256\n"
    "_POSIX_AIO_MAX 1\n_POSIX_THREAD_KEYS_MAX 128\n_POSIX_THREAD_THREADS_MAX 64\n"
    "_POSIX_THREAD_DESTRUCTOR_ITERATIONS 4\n_POSIX_SYMLINK_MAX 255\n_POSIX_SYMLOOP_MAX 8\n_POSIX_TTY_NAME_MAX 9\n"
    "_POSIX_TZNAME_MAX 6\n_POSIX_STREAM_MAX 8\n_POSIX_RE_DUP_MAX 255\n_POSIX_NGROUPS_MAX 8\n_POSIX_MAX_INPUT 255\n"
    "_POSIX_MAX_CANON 255\n_POSIX_LINK_MAX 8\n_POSIX_CLOCKRES_MIN 20000000\n_POSIX_DELAYTIMER_MAX 32\n"
    "_POSIX_TIMER_MAX 32\n_POSIX_RTSIG_MAX 8\n_POSIX_SIGQUEUE_MAX 32\n_POSIX_MQ_OPEN_MAX 8\n_POSIX_MQ_PRIO_MAX 32\n",
    "NGROUPS_MAX 65536\nMAX_INPUT 255\nMAX_CANON 255\nRTSIG_MAX 32\nXATTR_NAME_MAX 255\nXATTR_SIZE_MAX 65536\n"
    "XATTR_LIST_MAX 65536\n",
    "_POSIX2_LINE_MAX 2048\nLINE_MAX 2048\nCOLL_WEIGHTS_MAX 255\nCHARCLASS_NAME_MAX 2048\nBC_BASE_MAX 99\n"
    "BC_DIM_MAX 2048\nBC_SCALE_MAX 99\nBC_STRING_MAX 1000\nEXPR_NEST_MAX 32\nNZERO 20\nNL_ARGMAX 4096\n"
    "NL_LANGMAX 2048\nNL_MSGMAX 2147483647\nNL_SETMAX 2147483647\nNL_TEXTMAX 2147483647\n",
    "PRIO_MIN (-20)\nPRIO_MAX 20\nRUSAGE_LWP 1\n",
    "UIO_MAXIOV 1024\nRWF_HIPRI 1\nRWF_DSYNC 2\nRWF_SYNC 4\nRWF_NOWAIT 8\nRWF_APPEND 0x10\n",
    "TIOCSTI 0x5412\nTIOCGPTN 0x80045430UL\nTIOCSPTLCK 0x40045431\nTIOCGPTLCK 0x80045439UL\nTIOCGPKT 0x80045438UL\n"
    "TIOCGEXCL 0x80045440UL\nTIOCSIG 0x40045436\nTCGETA 0x5405\nTCSETA 0x5406\nTCSETAW 0x5407\nTCSETAF 0x5408\n"
    "TCGETS 0x5401\nTCSETS 0x5402\nTCSETSW 0x5403\nTCSETSF 0x5404\nTCSBRK 0x5409\nTCXONC 0x540A\nTCFLSH 0x540B\n"
    "TIOCEXCL 0x540C\nTIOCNXCL 0x540D\nTIOCGPGRP 0x540F\nTIOCSPGRP 0x5410\nTIOCMGET 0x5415\nTIOCMBIS 0x5416\n"
    "TIOCMBIC 0x5417\nTIOCMSET 0x5418\nTIOCGSOFTCAR 0x5419\nTIOCSSOFTCAR 0x541A\nTIOCINQ 0x541B\nTIOCLINUX 0x541C\n"
    "TIOCCONS 0x541D\nTIOCGSERIAL 0x541E\nTIOCSSERIAL 0x541F\nTIOCPKT 0x5420\nTIOCNOTTY 0x5422\nTIOCSETD 0x5423\n"
    "TIOCGETD 0x5424\nTCSBRKP 0x5425\nTIOCSBRK 0x5427\nTIOCCBRK 0x5428\nTIOCGSID 0x5429\nFIONCLEX 0x5450\n"
    "FIOCLEX 0x5451\nFIOQSIZE 0x5460\nTIOCM_LE 1\nTIOCM_DTR 2\nTIOCM_RTS 4\nTIOCM_ST 8\nTIOCM_SR 0x10\n"
    "TIOCM_CTS 0x20\nTIOCM_CAR 0x40\nTIOCM_CD 0x40\nTIOCM_RNG 0x80\nTIOCM_RI 0x80\nTIOCM_DSR 0x100\n"
    "SIOCGIFNAME 0x8910\nSIOCGIFCONF 0x8912\nSIOCGIFFLAGS 0x8913\nSIOCSIFFLAGS 0x8914\nSIOCGIFADDR 0x8915\n"
    "SIOCSIFADDR 0x8916\nSIOCGIFDSTADDR 0x8917\nSIOCSIFDSTADDR 0x8918\nSIOCGIFBRDADDR 0x8919\n"
    "SIOCSIFBRDADDR 0x891A\nSIOCGIFNETMASK 0x891B\nSIOCSIFNETMASK 0x891C\nSIOCGIFMETRIC 0x891D\n"
    "SIOCSIFMETRIC 0x891E\nSIOCGIFMTU 0x8921\nSIOCSIFMTU 0x8922\nSIOCSIFNAME 0x8923\nSIOCSIFHWADDR 0x8924\n"
    "SIOCGIFHWADDR 0x8927\nSIOCGIFINDEX 0x8933\nSIOCGARP 0x8954\nSIOCSARP 0x8955\nSIOCDARP 0x8953\n"
    "SIOCADDRT 0x890B\nSIOCDELRT 0x890C\nSIOCADDMULTI 0x8931\nSIOCDELMULTI 0x8932\nSIOCGIFTXQLEN 0x8942\n"
    "SIOCSIFTXQLEN 0x8943\n",
    "MADV_DONTDUMP 16\nMADV_DODUMP 17\nMADV_REMOVE 9\nMADV_MERGEABLE 12\nMADV_UNMERGEABLE 13\nMADV_COLD 20\n"
    "MADV_PAGEOUT 21\nMADV_WIPEONFORK 18\nMADV_KEEPONFORK 19\nMADV_POPULATE_READ 22\nMADV_POPULATE_WRITE 23\n"
    "MADV_COLLAPSE 25\nMADV_HWPOISON 100\nMAP_DENYWRITE 2048\nMAP_EXECUTABLE 4096\nMAP_NONBLOCK 65536\n"
    "MAP_SYNC 524288\nMAP_TYPE 15\nMAP_SHARED_VALIDATE 3\nMAP_HUGE_SHIFT 26\nMAP_HUGE_MASK 63\nMCL_CURRENT 1\n"
    "MCL_FUTURE 2\nMCL_ONFAULT 4\nMLOCK_ONFAULT 1\nMREMAP_DONTUNMAP 4\nMFD_HUGETLB 4\nPKEY_DISABLE_ACCESS 1\n"
    "PKEY_DISABLE_WRITE 2\n",
    "EUNATCH 49\nEREMOTEIO 121\nEDEADLOCK 35\nEBADFD 77\nECHRNG 44\nEL2NSYNC 45\nEL3HLT 46\nEL3RST 47\nELNRNG 48\n"
    "ENOCSI 50\nEL2HLT 51\nEBADE 52\nEBADR 53\nEXFULL 54\nENOANO 55\nEBADRQC 56\nEBADSLT 57\nEBFONT 59\nENOPKG 65\n"
    "EADV 68\nESRMNT 69\nECOMM 70\nEDOTDOT 73\nENOTUNIQ 76\nEREMCHG 78\nELIBACC 79\nELIBBAD 80\nELIBSCN 81\n"
    "ELIBMAX 82\nELIBEXEC 83\nERESTART 85\nESTRPIPE 86\nEUCLEAN 117\nENOTNAM 118\nENAVAIL 119\nEISNAM 120\n"
    "ENOMEDIUM 123\nEMEDIUMTYPE 124\nENOKEY 126\nEKEYEXPIRED 127\nEKEYREVOKED 128\nEKEYREJECTED 129\nERFKILL 132\n"
    "EHWPOISON 133\nETOOMANYREFS 109\nEUSERS 87\n",
    "REG_ESIZE 15\nREG_EEND 14\nREG_ERPAREN 16\nREG_ENOSYS (-1)\nREG_NOERROR 0\n",
    "STATX_TYPE 1\nSTATX_MODE 2\nSTATX_NLINK 4\nSTATX_UID 8\nSTATX_GID 16\nSTATX_ATIME 32\nSTATX_MTIME 64\n"
    "STATX_CTIME 128\nSTATX_INO 256\nSTATX_SIZE 512\nSTATX_BLOCKS 1024\nSTATX_BASIC_STATS 2047\nSTATX_BTIME 2048\n"
    "STATX_ALL 4095\nSTATX_MNT_ID 4096\nSTATX_DIOALIGN 8192\nSTATX_ATTR_COMPRESSED 4\nSTATX_ATTR_IMMUTABLE 16\n"
    "STATX_ATTR_APPEND 32\nSTATX_ATTR_NODUMP 64\nSTATX_ATTR_ENCRYPTED 2048\nSTATX_ATTR_AUTOMOUNT 4096\n"
    "STATX_ATTR_MOUNT_ROOT 8192\nSTATX_ATTR_VERITY 1048576\nSTATX_ATTR_DAX 2097152\n",
    "F_EXLCK 4\nF_SHLCK 8\nFAPPEND 1024\nFFSYNC 1052672\nFASYNC 8192\nFNONBLOCK 2048\nFNDELAY 2048\n"
    "AT_STATX_SYNC_AS_STAT 0\nAT_STATX_FORCE_SYNC 8192\nAT_STATX_DONT_SYNC 16384\nAT_STATX_SYNC_TYPE 24576\n"
    "FALLOC_FL_COLLAPSE_RANGE 8\nFALLOC_FL_ZERO_RANGE 16\nFALLOC_FL_INSERT_RANGE 32\nFALLOC_FL_UNSHARE_RANGE 64\n",
    "P_tmpdir \"/tmp\"\nL_ctermid 9\nL_cuserid 9\nRENAME_NOREPLACE 1\nRENAME_EXCHANGE 2\nRENAME_WHITEOUT 4\n",
    "SEEK_DATA 3\nSEEK_HOLE 4\n",
    "ARMAG \"!<arch>\\n\"\nSARMAG 8\nARFMAG \"`\\n\"\n",
    "NFDBITS 64\n",
    "MINSHORT (-32768)\nMINLONG (-9223372036854775807L - 1)\nMININT (-2147483647 - 1)\nMAXSHORT 32767\n"
    "MAXLONG 9223372036854775807L\nMAXINT 2147483647\nBITSPERBYTE 8\nCHARBITS 8\nSHORTBITS 16\nINTBITS 32\n"
    "LONGBITS 64\nPTRBITS 64\nDOUBLEBITS 64\nFLOATBITS 32\nMAXDOUBLE 1.7976931348623157e+308\n"
    "MINDOUBLE 2.2250738585072014e-308\nMINFLOAT 1.17549435e-38F\nDMINEXP (-1021)\nFMINEXP (-125)\nDMAXEXP 1024\n"
    "FMAXEXP 128\nMAXFLOAT 3.40282347e+38F\n",
};

// Lists and queues in the elements themselves. SIMPLEQ is STAILQ under another name
inline constexpr const char* c_queue_macros =
    "SLIST_HEAD(name, type) struct name { struct type* slh_first; }\n"
    "SLIST_HEAD_INITIALIZER(head) { 0 }\n"
    "SLIST_ENTRY(type) struct { struct type* sle_next; }\n"
    "SLIST_INIT(head) do { (head)->slh_first = 0; } while (0)\n"
    "SLIST_INSERT_AFTER(at, elm, field) do { (elm)->field.sle_next = (at)->field.sle_next; (at)->field.sle_next = "
    "(elm); } while (0)\n"
    "SLIST_INSERT_HEAD(head, elm, field) do { (elm)->field.sle_next = (head)->slh_first; (head)->slh_first = "
    "(elm); } while (0)\n"
    "SLIST_REMOVE_HEAD(head, field) do { (head)->slh_first = (head)->slh_first->field.sle_next; } while (0)\n"
    "SLIST_REMOVE(head, elm, type, field) do { if ((head)->slh_first == (elm)) (head)->slh_first = "
    "(elm)->field.sle_next; else { struct type* __q = (head)->slh_first; while (__q->field.sle_next != (elm)) __q "
    "= __q->field.sle_next; __q->field.sle_next = __q->field.sle_next->field.sle_next; } } while (0)\n"
    "SLIST_FOREACH(var, head, field) for ((var) = (head)->slh_first; (var); (var) = (var)->field.sle_next)\n"
    "SLIST_EMPTY(head) ((head)->slh_first == 0)\n"
    "SLIST_FIRST(head) ((head)->slh_first)\n"
    "SLIST_NEXT(elm, field) ((elm)->field.sle_next)\n"
    "LIST_HEAD(name, type) struct name { struct type* lh_first; }\n"
    "LIST_HEAD_INITIALIZER(head) { 0 }\n"
    "LIST_ENTRY(type) struct { struct type* le_next; struct type** le_prev; }\n"
    "LIST_INIT(head) do { (head)->lh_first = 0; } while (0)\n"
    "LIST_INSERT_AFTER(at, elm, field) do { if (((elm)->field.le_next = (at)->field.le_next) != 0) "
    "(at)->field.le_next->field.le_prev = &(elm)->field.le_next; (at)->field.le_next = (elm); (elm)->field.le_prev "
    "= &(at)->field.le_next; } while (0)\n"
    "LIST_INSERT_BEFORE(at, elm, field) do { (elm)->field.le_prev = (at)->field.le_prev; (elm)->field.le_next = "
    "(at); *(at)->field.le_prev = (elm); (at)->field.le_prev = &(elm)->field.le_next; } while (0)\n"
    "LIST_INSERT_HEAD(head, elm, field) do { if (((elm)->field.le_next = (head)->lh_first) != 0) "
    "(head)->lh_first->field.le_prev = &(elm)->field.le_next; (head)->lh_first = (elm); (elm)->field.le_prev = "
    "&(head)->lh_first; } while (0)\n"
    "LIST_REMOVE(elm, field) do { if ((elm)->field.le_next != 0) (elm)->field.le_next->field.le_prev = "
    "(elm)->field.le_prev; *(elm)->field.le_prev = (elm)->field.le_next; } while (0)\n"
    "LIST_FOREACH(var, head, field) for ((var) = (head)->lh_first; (var); (var) = (var)->field.le_next)\n"
    "LIST_EMPTY(head) ((head)->lh_first == 0)\n"
    "LIST_FIRST(head) ((head)->lh_first)\n"
    "LIST_NEXT(elm, field) ((elm)->field.le_next)\n"
    "_TAILQ_HEAD(name, type, qual) struct name { qual type* tqh_first; qual type* qual* tqh_last; }\n"
    "TAILQ_HEAD(name, type) _TAILQ_HEAD(name, struct type,)\n"
    "TAILQ_HEAD_INITIALIZER(head) { 0, &(head).tqh_first }\n"
    "_TAILQ_ENTRY(type, qual) struct { qual type* tqe_next; qual type* qual* tqe_prev; }\n"
    "TAILQ_ENTRY(type) _TAILQ_ENTRY(struct type,)\n"
    "TAILQ_INIT(head) do { (head)->tqh_first = 0; (head)->tqh_last = &(head)->tqh_first; } while (0)\n"
    "TAILQ_INSERT_HEAD(head, elm, field) do { if (((elm)->field.tqe_next = (head)->tqh_first) != 0) "
    "(head)->tqh_first->field.tqe_prev = &(elm)->field.tqe_next; else (head)->tqh_last = &(elm)->field.tqe_next; "
    "(head)->tqh_first = (elm); (elm)->field.tqe_prev = &(head)->tqh_first; } while (0)\n"
    "TAILQ_INSERT_TAIL(head, elm, field) do { (elm)->field.tqe_next = 0; (elm)->field.tqe_prev = (head)->tqh_last; "
    "*(head)->tqh_last = (elm); (head)->tqh_last = &(elm)->field.tqe_next; } while (0)\n"
    "TAILQ_INSERT_AFTER(head, at, elm, field) do { if (((elm)->field.tqe_next = (at)->field.tqe_next) != 0) "
    "(elm)->field.tqe_next->field.tqe_prev = &(elm)->field.tqe_next; else (head)->tqh_last = "
    "&(elm)->field.tqe_next; (at)->field.tqe_next = (elm); (elm)->field.tqe_prev = &(at)->field.tqe_next; } while "
    "(0)\n"
    "TAILQ_INSERT_BEFORE(at, elm, field) do { (elm)->field.tqe_prev = (at)->field.tqe_prev; (elm)->field.tqe_next "
    "= (at); *(at)->field.tqe_prev = (elm); (at)->field.tqe_prev = &(elm)->field.tqe_next; } while (0)\n"
    "TAILQ_REMOVE(head, elm, field) do { if ((elm)->field.tqe_next != 0) (elm)->field.tqe_next->field.tqe_prev = "
    "(elm)->field.tqe_prev; else (head)->tqh_last = (elm)->field.tqe_prev; *(elm)->field.tqe_prev = "
    "(elm)->field.tqe_next; } while (0)\n"
    "TAILQ_FOREACH(var, head, field) for ((var) = (head)->tqh_first; (var); (var) = (var)->field.tqe_next)\n"
    "TAILQ_FOREACH_REVERSE(var, head, headname, field) for ((var) = TAILQ_LAST(head, headname); (var); (var) = "
    "TAILQ_PREV(var, headname, field))\n"
    "TAILQ_CONCAT(head1, head2, field) do { if (!TAILQ_EMPTY(head2)) { *(head1)->tqh_last = (head2)->tqh_first; "
    "(head2)->tqh_first->field.tqe_prev = (head1)->tqh_last; (head1)->tqh_last = (head2)->tqh_last; "
    "TAILQ_INIT(head2); } } while (0)\n"
    "TAILQ_EMPTY(head) ((head)->tqh_first == 0)\n"
    "TAILQ_FIRST(head) ((head)->tqh_first)\n"
    "TAILQ_NEXT(elm, field) ((elm)->field.tqe_next)\n"
    "TAILQ_LAST(head, headname) (*(((struct headname*)((head)->tqh_last))->tqh_last))\n"
    "TAILQ_PREV(elm, headname, field) (*(((struct headname*)((elm)->field.tqe_prev))->tqh_last))\n"
    "CIRCLEQ_HEAD(name, type) struct name { struct type* cqh_first; struct type* cqh_last; }\n"
    "CIRCLEQ_HEAD_INITIALIZER(head) { (void*)&head, (void*)&head }\n"
    "CIRCLEQ_ENTRY(type) struct { struct type* cqe_next; struct type* cqe_prev; }\n"
    "CIRCLEQ_INIT(head) do { (head)->cqh_first = (void*)(head); (head)->cqh_last = (void*)(head); } while (0)\n"
    "CIRCLEQ_INSERT_AFTER(head, at, elm, field) do { (elm)->field.cqe_next = (at)->field.cqe_next; "
    "(elm)->field.cqe_prev = (at); if ((at)->field.cqe_next == (void*)(head)) (head)->cqh_last = (elm); else "
    "(at)->field.cqe_next->field.cqe_prev = (elm); (at)->field.cqe_next = (elm); } while (0)\n"
    "CIRCLEQ_INSERT_BEFORE(head, at, elm, field) do { (elm)->field.cqe_next = (at); (elm)->field.cqe_prev = "
    "(at)->field.cqe_prev; if ((at)->field.cqe_prev == (void*)(head)) (head)->cqh_first = (elm); else "
    "(at)->field.cqe_prev->field.cqe_next = (elm); (at)->field.cqe_prev = (elm); } while (0)\n"
    "CIRCLEQ_INSERT_HEAD(head, elm, field) do { (elm)->field.cqe_next = (head)->cqh_first; (elm)->field.cqe_prev = "
    "(void*)(head); if ((head)->cqh_last == (void*)(head)) (head)->cqh_last = (elm); else "
    "(head)->cqh_first->field.cqe_prev = (elm); (head)->cqh_first = (elm); } while (0)\n"
    "CIRCLEQ_INSERT_TAIL(head, elm, field) do { (elm)->field.cqe_next = (void*)(head); (elm)->field.cqe_prev = "
    "(head)->cqh_last; if ((head)->cqh_first == (void*)(head)) (head)->cqh_first = (elm); else "
    "(head)->cqh_last->field.cqe_next = (elm); (head)->cqh_last = (elm); } while (0)\n"
    "CIRCLEQ_REMOVE(head, elm, field) do { if ((elm)->field.cqe_next == (void*)(head)) (head)->cqh_last = "
    "(elm)->field.cqe_prev; else (elm)->field.cqe_next->field.cqe_prev = (elm)->field.cqe_prev; if "
    "((elm)->field.cqe_prev == (void*)(head)) (head)->cqh_first = (elm)->field.cqe_next; else "
    "(elm)->field.cqe_prev->field.cqe_next = (elm)->field.cqe_next; } while (0)\n"
    "CIRCLEQ_FOREACH(var, head, field) for ((var) = (head)->cqh_first; (var) != (const void*)(head); (var) = "
    "(var)->field.cqe_next)\n"
    "CIRCLEQ_FOREACH_REVERSE(var, head, field) for ((var) = (head)->cqh_last; (var) != (const void*)(head); (var) "
    "= (var)->field.cqe_prev)\n"
    "CIRCLEQ_EMPTY(head) ((head)->cqh_first == (void*)(head))\n"
    "CIRCLEQ_FIRST(head) ((head)->cqh_first)\n"
    "CIRCLEQ_LAST(head) ((head)->cqh_last)\n"
    "CIRCLEQ_NEXT(elm, field) ((elm)->field.cqe_next)\n"
    "CIRCLEQ_PREV(elm, field) ((elm)->field.cqe_prev)\n"
    "CIRCLEQ_LOOP_NEXT(head, elm, field) ((elm)->field.cqe_next == (void*)(head) ? (head)->cqh_first : "
    "(elm)->field.cqe_next)\n"
    "CIRCLEQ_LOOP_PREV(head, elm, field) ((elm)->field.cqe_prev == (void*)(head) ? (head)->cqh_last : "
    "(elm)->field.cqe_prev)\n";
inline constexpr const char* c_simple_queue_macros =
    "STAILQ_HEAD(name, type) struct name { struct type* stqh_first; struct type** stqh_last; }\n"
    "STAILQ_HEAD_INITIALIZER(head) { 0, &(head).stqh_first }\n"
    "STAILQ_ENTRY(type) struct { struct type* stqe_next; }\n"
    "STAILQ_INIT(head) do { (head)->stqh_first = 0; (head)->stqh_last = &(head)->stqh_first; } while (0)\n"
    "STAILQ_INSERT_HEAD(head, elm, field) do { if (((elm)->field.stqe_next = (head)->stqh_first) == 0) "
    "(head)->stqh_last = &(elm)->field.stqe_next; (head)->stqh_first = (elm); } while (0)\n"
    "STAILQ_INSERT_TAIL(head, elm, field) do { (elm)->field.stqe_next = 0; *(head)->stqh_last = (elm); "
    "(head)->stqh_last = &(elm)->field.stqe_next; } while (0)\n"
    "STAILQ_INSERT_AFTER(head, at, elm, field) do { if (((elm)->field.stqe_next = (at)->field.stqe_next) == 0) "
    "(head)->stqh_last = &(elm)->field.stqe_next; (at)->field.stqe_next = (elm); } while (0)\n"
    "STAILQ_REMOVE_HEAD(head, field) do { if (((head)->stqh_first = (head)->stqh_first->field.stqe_next) == 0) "
    "(head)->stqh_last = &(head)->stqh_first; } while (0)\n"
    "STAILQ_REMOVE(head, elm, type, field) do { if ((head)->stqh_first == (elm)) { STAILQ_REMOVE_HEAD(head, "
    "field); } else { struct type* __q = (head)->stqh_first; while (__q->field.stqe_next != (elm)) __q = "
    "__q->field.stqe_next; if ((__q->field.stqe_next = __q->field.stqe_next->field.stqe_next) == 0) "
    "(head)->stqh_last = &__q->field.stqe_next; } } while (0)\n"
    "STAILQ_FOREACH(var, head, field) for ((var) = (head)->stqh_first; (var); (var) = (var)->field.stqe_next)\n"
    "STAILQ_CONCAT(head1, head2) do { if (!STAILQ_EMPTY(head2)) { *(head1)->stqh_last = (head2)->stqh_first; "
    "(head1)->stqh_last = (head2)->stqh_last; STAILQ_INIT(head2); } } while (0)\n"
    "STAILQ_EMPTY(head) ((head)->stqh_first == 0)\n"
    "STAILQ_FIRST(head) ((head)->stqh_first)\n"
    "STAILQ_NEXT(elm, field) ((elm)->field.stqe_next)\n";

}
