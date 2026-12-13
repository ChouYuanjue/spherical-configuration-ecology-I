import SphereWork.M436.Core

namespace Sphere.Work.M436

def subTree_0 : BTree := .leaf 1
theorem ok_subTree_0 : treeCheck subTree_0 0 5120 0 4096 = true := by decide +kernel
def subTree_1 : BTree := .splitX 6144 (.leaf 1) (.splitA 1280 (.splitX 7168 (.leaf 1) (.splitA 640 (.splitX 7680 (.leaf 1) (.leaf 1)) (.splitX 7680 (.leaf 1) (.leaf 1)))) (.splitX 7168 (.leaf 1) (.splitA 1920 (.splitX 7680 (.leaf 1) (.leaf 1)) (.splitX 7680 (.leaf 1) (.leaf 1)))))
theorem ok_subTree_1 : treeCheck subTree_1 0 2560 4096 8192 = true := by decide +kernel
def subTree_2 : BTree := .leaf 1
theorem ok_subTree_2 : treeCheck subTree_2 2560 5120 4096 6144 = true := by decide +kernel
def subTree_3 : BTree := .splitX 7168 (.splitA 3200 (.leaf 1) (.splitX 6656 (.leaf 1) (.leaf 1))) (.splitA 3200 (.splitX 7680 (.splitA 2880 (.leaf 1) (.splitX 7424 (.leaf 1) (.leaf 1))) (.leaf 2)) (.splitX 7680 (.splitA 3520 (.splitX 7424 (.leaf 1) (.leaf 1)) (.splitX 7424 (.leaf 1) (.leaf 1))) (.leaf 2)))
theorem ok_subTree_3 : treeCheck subTree_3 2560 3840 6144 8192 = true := by decide +kernel
def subTree_4 : BTree := .splitA 4480 (.splitX 6656 (.leaf 1) (.splitA 4160 (.leaf 1) (.splitX 6912 (.leaf 1) (.leaf 1)))) (.splitX 6656 (.leaf 1) (.splitA 4800 (.splitX 6912 (.leaf 1) (.leaf 1)) (.splitX 6912 (.leaf 1) (.leaf 2))))
theorem ok_subTree_4 : treeCheck subTree_4 3840 5120 6144 7168 = true := by decide +kernel
def subTree_5 : BTree := .splitA 4480 (.splitX 7680 (.splitA 4160 (.splitX 7424 (.leaf 1) (.leaf 1)) (.splitX 7424 (.leaf 1) (.leaf 2))) (.leaf 2)) (.splitX 7680 (.splitA 4800 (.splitX 7424 (.leaf 2) (.leaf 2)) (.splitX 7424 (.leaf 2) (.leaf 2))) (.leaf 2))
theorem ok_subTree_5 : treeCheck subTree_5 3840 5120 7168 8192 = true := by decide +kernel
def subTree_6 : BTree := .leaf 1
theorem ok_subTree_6 : treeCheck subTree_6 5120 7680 0 4096 = true := by decide +kernel
def subTree_7 : BTree := .splitX 2048 (.splitA 8960 (.leaf 1) (.splitX 1024 (.splitA 9600 (.leaf 1) (.leaf 1)) (.splitA 9600 (.leaf 1) (.leaf 1)))) (.splitA 8960 (.splitX 3072 (.leaf 1) (.splitA 8320 (.leaf 1) (.leaf 1))) (.splitX 3072 (.splitA 9600 (.leaf 1) (.splitX 2560 (.leaf 1) (.leaf 1))) (.splitA 9600 (.splitX 3584 (.leaf 1) (.splitA 9280 (.leaf 1) (.leaf 1))) (.splitX 3584 (.leaf 1) (.leaf 1)))))
theorem ok_subTree_7 : treeCheck subTree_7 7680 10240 0 4096 = true := by decide +kernel
def subTree_8 : BTree := .splitX 5120 (.leaf 1) (.splitA 5760 (.leaf 1) (.splitX 5632 (.leaf 1) (.leaf 1)))
theorem ok_subTree_8 : treeCheck subTree_8 5120 6400 4096 6144 = true := by decide +kernel
def subTree_9 : BTree := .leaf 1
theorem ok_subTree_9 : treeCheck subTree_9 6400 7680 4096 5120 = true := by decide +kernel
def subTree_10 : BTree := .splitX 5632 (.leaf 1) (.splitA 6720 (.splitX 5888 (.leaf 1) (.leaf 1)) (.splitX 5888 (.leaf 1) (.leaf 2)))
theorem ok_subTree_10 : treeCheck subTree_10 6400 7040 5120 6144 = true := by decide +kernel
def subTree_11 : BTree := .splitX 5632 (.splitA 7360 (.leaf 1) (.splitX 5376 (.leaf 1) (.leaf 1))) (.splitA 7360 (.splitX 5888 (.leaf 1) (.splitA 7200 (.leaf 2) (.leaf 2))) (.splitX 5888 (.splitA 7520 (.leaf 1) (.leaf 2)) (.splitA 7520 (.splitX 6016 (.leaf 1) (.leaf 2)) (.splitX 6016 (.leaf 2) (.leaf 2)))))
theorem ok_subTree_11 : treeCheck subTree_11 7040 7680 5120 6144 = true := by decide +kernel
def subTree_12 : BTree := .splitX 6656 (.splitA 5440 (.leaf 1) (.splitX 6400 (.leaf 1) (.leaf 1))) (.splitA 5440 (.splitX 6912 (.leaf 1) (.splitA 5280 (.leaf 2) (.leaf 2))) (.splitX 6912 (.splitA 5600 (.leaf 2) (.leaf 2)) (.splitA 5600 (.splitX 7040 (.leaf 1) (.leaf 2)) (.splitX 7040 (.leaf 2) (.leaf 2)))))
theorem ok_subTree_12 : treeCheck subTree_12 5120 5760 6144 7168 = true := by decide +kernel
def subTree_13 : BTree := .splitA 6080 (.splitX 6400 (.leaf 1) (.leaf 2)) (.splitX 6400 (.leaf 1) (.splitA 6240 (.leaf 2) (.splitX 6528 (.leaf 1) (.leaf 2))))
theorem ok_subTree_13 : treeCheck subTree_13 5760 6400 6144 6656 = true := by decide +kernel
def subTree_14 : BTree := .splitX 6912 (.splitA 5920 (.splitX 6784 (.leaf 1) (.leaf 2)) (.splitX 6784 (.leaf 1) (.leaf 2))) (.splitA 5920 (.splitX 7040 (.leaf 2) (.leaf 2)) (.splitX 7040 (.leaf 2) (.leaf 2)))
theorem ok_subTree_14 : treeCheck subTree_14 5760 6080 6656 7168 = true := by decide +kernel
def subTree_15 : BTree := .splitX 6912 (.splitA 6240 (.splitX 6784 (.leaf 2) (.leaf 2)) (.splitX 6784 (.leaf 2) (.splitA 6320 (.leaf 2) (.splitX 6848 (.leaf 2) (.leaf 2))))) (.splitA 6240 (.splitX 7040 (.splitA 6160 (.leaf 2) (.leaf 2)) (.leaf 2)) (.splitX 7040 (.splitA 6320 (.splitX 6976 (.leaf 2) (.leaf 2)) (.splitX 6976 (.leaf 2) (.leaf 2))) (.splitA 6320 (.leaf 2) (.leaf 2))))
theorem ok_subTree_15 : treeCheck subTree_15 6080 6400 6656 7168 = true := by decide +kernel
def subTree_16 : BTree := .splitA 5760 (.splitX 7680 (.splitA 5440 (.splitX 7424 (.leaf 2) (.leaf 2)) (.splitX 7424 (.splitA 5600 (.leaf 2) (.leaf 2)) (.leaf 2))) (.leaf 2)) (.splitX 7680 (.splitA 6080 (.splitX 7424 (.splitA 5920 (.leaf 2) (.splitX 7296 (.leaf 2) (.leaf 2))) (.leaf 2)) (.splitX 7424 (.splitA 6240 (.splitX 7296 (.leaf 2) (.leaf 2)) (.splitX 7296 (.leaf 2) (.leaf 2))) (.leaf 2))) (.leaf 1))
theorem ok_subTree_16 : treeCheck subTree_16 5120 6400 7168 8192 = true := by decide +kernel
def subTree_17 : BTree := .splitX 6400 (.splitA 6560 (.leaf 1) (.leaf 2)) (.splitA 6560 (.splitX 6528 (.leaf 2) (.leaf 2)) (.splitX 6528 (.leaf 2) (.leaf 2)))
theorem ok_subTree_17 : treeCheck subTree_17 6400 6720 6144 6656 = true := by decide +kernel
def subTree_18 : BTree := .splitX 6400 (.splitA 6880 (.splitX 6272 (.leaf 1) (.leaf 2)) (.splitX 6272 (.leaf 1) (.leaf 2))) (.splitA 6880 (.splitX 6528 (.leaf 2) (.splitA 6800 (.leaf 2) (.splitX 6592 (.leaf 2) (.leaf 2)))) (.splitX 6528 (.splitA 6960 (.leaf 2) (.leaf 2)) (.splitA 6960 (.splitX 6592 (.leaf 2) (.leaf 2)) (.splitX 6592 (.leaf 2) (.splitA 7000 (.leaf 2) (.leaf 2))))))
theorem ok_subTree_18 : treeCheck subTree_18 6720 7040 6144 6656 = true := by decide +kernel
def subTree_19 : BTree := .splitX 6784 (.splitA 6480 (.leaf 2) (.leaf 2)) (.splitA 6480 (.splitX 6848 (.leaf 2) (.leaf 2)) (.splitX 6848 (.leaf 2) (.splitA 6520 (.leaf 2) (.leaf 2))))
theorem ok_subTree_19 : treeCheck subTree_19 6400 6560 6656 6912 = true := by decide +kernel
def subTree_20 : BTree := .splitA 6640 (.splitX 6720 (.leaf 2) (.leaf 2)) (.splitX 6720 (.leaf 2) (.splitA 6680 (.leaf 2) (.leaf 2)))
theorem ok_subTree_20 : treeCheck subTree_20 6560 6720 6656 6784 = true := by decide +kernel
def subTree_21 : BTree := .splitX 6848 (.splitA 6600 (.leaf 2) (.leaf 2)) (.splitA 6600 (.splitX 6880 (.leaf 2) (.leaf 2)) (.splitX 6880 (.leaf 2) (.leaf 2)))
theorem ok_subTree_21 : treeCheck subTree_21 6560 6640 6784 6912 = true := by decide +kernel
def subTree_22 : BTree := .splitX 6848 (.splitA 6680 (.splitX 6816 (.leaf 2) (.leaf 2)) (.splitX 6816 (.leaf 2) (.splitA 6700 (.leaf 2) (.leaf 2)))) (.splitA 6680 (.splitX 6880 (.leaf 2) (.leaf 2)) (.splitX 6880 (.splitA 6700 (.leaf 2) (.splitX 6864 (.leaf 2) (.leaf 2))) (.splitA 6700 (.leaf 2) (.leaf 2))))
theorem ok_subTree_22 : treeCheck subTree_22 6640 6720 6784 6912 = true := by decide +kernel
def subTree_23 : BTree := .splitX 7040 (.splitA 6480 (.splitX 6976 (.leaf 2) (.leaf 2)) (.splitX 6976 (.splitA 6520 (.leaf 2) (.leaf 2)) (.leaf 2))) (.splitA 6480 (.leaf 2) (.splitX 7104 (.leaf 2) (.leaf 2)))
theorem ok_subTree_23 : treeCheck subTree_23 6400 6560 6912 7168 = true := by decide +kernel
def subTree_24 : BTree := .splitX 7040 (.splitA 6640 (.splitX 6976 (.splitA 6600 (.leaf 2) (.splitX 6944 (.leaf 2) (.leaf 2))) (.leaf 2)) (.splitX 6976 (.splitA 6680 (.splitX 6944 (.leaf 2) (.leaf 2)) (.splitX 6944 (.leaf 2) (.leaf 2))) (.leaf 2))) (.splitA 6640 (.leaf 2) (.leaf 2))
theorem ok_subTree_24 : treeCheck subTree_24 6560 6720 6912 7168 = true := by decide +kernel
def subTree_25 : BTree := .splitA 6800 (.splitX 6720 (.leaf 2) (.splitA 6760 (.splitX 6752 (.leaf 2) (.leaf 2)) (.splitX 6752 (.leaf 2) (.leaf 2)))) (.splitX 6720 (.splitA 6840 (.leaf 2) (.leaf 2)) (.splitA 6840 (.splitX 6752 (.leaf 2) (.splitA 6820 (.leaf 2) (.splitX 6768 (.leaf 2) (.leaf 2)))) (.splitX 6752 (.leaf 2) (.splitA 6860 (.splitX 6768 (.leaf 2) (.leaf 2)) (.splitX 6768 (.leaf 2) (.leaf 2))))))
theorem ok_subTree_25 : treeCheck subTree_25 6720 6880 6656 6784 = true := by decide +kernel
def subTree_26 : BTree := .splitX 6816 (.splitA 6740 (.leaf 2) (.leaf 2)) (.splitA 6740 (.splitX 6832 (.leaf 2) (.leaf 2)) (.splitX 6832 (.leaf 2) (.leaf 2)))
theorem ok_subTree_26 : treeCheck subTree_26 6720 6760 6784 6848 = true := by decide +kernel
def subTree_27 : BTree := .splitA 6780 (.splitX 6800 (.leaf 2) (.leaf 2)) (.splitX 6800 (.leaf 2) (.leaf 2))
theorem ok_subTree_27 : treeCheck subTree_27 6760 6800 6784 6816 = true := by decide +kernel
def subTree_28 : BTree := .splitX 6832 (.splitA 6770 (.leaf 2) (.leaf 2)) (.splitA 6770 (.leaf 2) (.splitX 6840 (.leaf 2) (.leaf 2)))
theorem ok_subTree_28 : treeCheck subTree_28 6760 6780 6816 6848 = true := by decide +kernel
def subTree_29 : BTree := .splitX 6832 (.splitA 6790 (.splitX 6824 (.leaf 2) (.leaf 2)) (.splitX 6824 (.leaf 2) (.splitA 6795 (.leaf 2) (.leaf 2)))) (.splitA 6790 (.splitX 6840 (.leaf 2) (.leaf 2)) (.splitX 6840 (.splitA 6795 (.leaf 2) (.splitX 6836 (.leaf 2) (.leaf 2))) (.splitA 6795 (.leaf 2) (.leaf 2))))
theorem ok_subTree_29 : treeCheck subTree_29 6780 6800 6816 6848 = true := by decide +kernel
def subTree_30 : BTree := .splitX 6880 (.splitA 6740 (.splitX 6864 (.leaf 2) (.leaf 2)) (.splitX 6864 (.splitA 6750 (.leaf 2) (.leaf 2)) (.leaf 2))) (.splitA 6740 (.splitX 6896 (.leaf 2) (.leaf 2)) (.splitX 6896 (.leaf 2) (.leaf 2)))
theorem ok_subTree_30 : treeCheck subTree_30 6720 6760 6848 6912 = true := by decide +kernel
def subTree_31 : BTree := .splitX 6880 (.splitA 6780 (.splitX 6864 (.splitA 6770 (.leaf 2) (.splitX 6856 (.leaf 2) (.leaf 2))) (.leaf 2)) (.splitX 6864 (.splitA 6790 (.splitX 6856 (.leaf 2) (.leaf 2)) (.splitX 6856 (.leaf 2) (.leaf 2))) (.splitA 6790 (.leaf 2) (.leaf 2)))) (.splitA 6780 (.splitX 6896 (.leaf 2) (.leaf 2)) (.splitX 6896 (.leaf 2) (.leaf 2)))
theorem ok_subTree_31 : treeCheck subTree_31 6760 6800 6848 6912 = true := by decide +kernel
def subTree_32 : BTree := .splitX 6816 (.splitA 6820 (.splitX 6800 (.leaf 2) (.leaf 0)) (.splitX 6800 (.splitA 6830 (.leaf 2) (.leaf 2)) (.leaf 0))) (.leaf 0)
theorem ok_subTree_32 : treeCheck subTree_32 6800 6840 6784 6848 = true := by decide +kernel
def subTree_33 : BTree := .splitA 6860 (.splitX 6800 (.splitA 6850 (.splitX 6792 (.leaf 2) (.leaf 2)) (.splitX 6792 (.leaf 2) (.leaf 2))) (.leaf 0)) (.splitX 6800 (.splitA 6870 (.splitX 6792 (.leaf 2) (.leaf 2)) (.splitX 6792 (.leaf 2) (.leaf 2))) (.splitA 6870 (.splitX 6808 (.leaf 2) (.leaf 2)) (.splitX 6808 (.leaf 2) (.leaf 2))))
theorem ok_subTree_33 : treeCheck subTree_33 6840 6880 6784 6816 = true := by decide +kernel
def subTree_34 : BTree := .splitA 6860 (.leaf 0) (.splitX 6832 (.splitA 6870 (.splitX 6824 (.leaf 2) (.leaf 2)) (.splitX 6824 (.leaf 2) (.leaf 2))) (.leaf 2))
theorem ok_subTree_34 : treeCheck subTree_34 6840 6880 6816 6848 = true := by decide +kernel
def subTree_35 : BTree := .splitA 6840 (.splitX 6880 (.splitA 6820 (.splitX 6864 (.splitA 6810 (.splitX 6856 (.leaf 0) (.leaf 2)) (.splitX 6856 (.leaf 0) (.leaf 2))) (.leaf 2)) (.splitX 6864 (.splitA 6830 (.leaf 2) (.leaf 2)) (.leaf 2))) (.splitA 6820 (.leaf 2) (.leaf 2))) (.splitX 6880 (.splitA 6860 (.splitX 6864 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2))
theorem ok_subTree_35 : treeCheck subTree_35 6800 6880 6848 6912 = true := by decide +kernel
def subTree_36 : BTree := .splitX 6720 (.splitA 6920 (.splitX 6688 (.leaf 2) (.leaf 2)) (.splitX 6688 (.leaf 2) (.leaf 2))) (.splitA 6920 (.splitX 6752 (.splitA 6900 (.leaf 2) (.leaf 2)) (.splitA 6900 (.splitX 6768 (.leaf 2) (.leaf 2)) (.splitX 6768 (.leaf 2) (.leaf 2)))) (.splitX 6752 (.splitA 6940 (.leaf 2) (.leaf 2)) (.splitA 6940 (.splitX 6768 (.leaf 2) (.leaf 2)) (.leaf 2))))
theorem ok_subTree_36 : treeCheck subTree_36 6880 6960 6656 6784 = true := by decide +kernel
def subTree_37 : BTree := .splitX 6720 (.splitA 7000 (.splitX 6688 (.leaf 2) (.leaf 2)) (.splitX 6688 (.leaf 2) (.leaf 2))) (.splitA 7000 (.splitX 6752 (.leaf 2) (.leaf 2)) (.splitX 6752 (.leaf 2) (.leaf 2)))
theorem ok_subTree_37 : treeCheck subTree_37 6960 7040 6656 6784 = true := by decide +kernel
def subTree_38 : BTree := .splitA 6920 (.splitX 6816 (.splitA 6900 (.splitX 6800 (.splitA 6890 (.leaf 2) (.leaf 2)) (.splitA 6890 (.splitX 6808 (.leaf 2) (.leaf 2)) (.leaf 2))) (.splitX 6800 (.leaf 2) (.leaf 2))) (.splitA 6900 (.splitX 6832 (.splitA 6890 (.leaf 2) (.leaf 2)) (.leaf 2)) (.splitX 6832 (.leaf 2) (.leaf 2)))) (.splitX 6816 (.splitA 6940 (.splitX 6800 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2))
theorem ok_subTree_38 : treeCheck subTree_38 6880 6960 6784 6848 = true := by decide +kernel
def subTree_39 : BTree := .splitA 6920 (.splitX 6880 (.leaf 2) (.leaf 2)) (.leaf 2)
theorem ok_subTree_39 : treeCheck subTree_39 6880 6960 6848 6912 = true := by decide +kernel
def subTree_40 : BTree := .splitX 6848 (.splitA 7000 (.splitX 6816 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2)
theorem ok_subTree_40 : treeCheck subTree_40 6960 7040 6784 6912 = true := by decide +kernel
def subTree_41 : BTree := .splitA 6880 (.splitX 7040 (.splitA 6800 (.splitX 6976 (.splitA 6760 (.splitX 6944 (.leaf 2) (.leaf 2)) (.splitX 6944 (.leaf 2) (.leaf 2))) (.leaf 2)) (.splitX 6976 (.splitA 6840 (.leaf 2) (.leaf 2)) (.leaf 2))) (.leaf 2)) (.splitX 7040 (.splitA 6960 (.splitX 6976 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2))
theorem ok_subTree_41 : treeCheck subTree_41 6720 7040 6912 7168 = true := by decide +kernel
def subTree_42 : BTree := .splitX 6400 (.splitA 7200 (.splitX 6272 (.leaf 2) (.leaf 2)) (.splitX 6272 (.leaf 2) (.leaf 2))) (.splitA 7200 (.splitX 6528 (.splitA 7120 (.leaf 2) (.leaf 2)) (.splitA 7120 (.splitX 6592 (.leaf 2) (.leaf 2)) (.splitX 6592 (.leaf 2) (.leaf 2)))) (.splitX 6528 (.splitA 7280 (.leaf 2) (.leaf 2)) (.splitA 7280 (.splitX 6592 (.leaf 2) (.leaf 2)) (.leaf 2))))
theorem ok_subTree_42 : treeCheck subTree_42 7040 7360 6144 6656 = true := by decide +kernel
def subTree_43 : BTree := .splitX 6400 (.splitA 7520 (.splitX 6272 (.leaf 2) (.leaf 2)) (.splitX 6272 (.leaf 2) (.leaf 2))) (.splitA 7520 (.splitX 6528 (.leaf 2) (.leaf 2)) (.splitX 6528 (.leaf 2) (.leaf 2)))
theorem ok_subTree_43 : treeCheck subTree_43 7360 7680 6144 6656 = true := by decide +kernel
def subTree_44 : BTree := .splitX 6912 (.splitA 7200 (.splitX 6784 (.splitA 7120 (.splitX 6720 (.splitA 7080 (.leaf 2) (.leaf 2)) (.splitA 7080 (.leaf 2) (.leaf 2))) (.splitX 6720 (.leaf 2) (.leaf 2))) (.splitA 7120 (.splitX 6848 (.leaf 2) (.leaf 2)) (.leaf 2))) (.splitX 6784 (.splitA 7280 (.splitX 6720 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2))) (.splitA 7200 (.splitX 7040 (.leaf 2) (.leaf 2)) (.leaf 2))
theorem ok_subTree_44 : treeCheck subTree_44 7040 7360 6656 7168 = true := by decide +kernel
def subTree_45 : BTree := .splitX 6912 (.splitA 7520 (.splitX 6784 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2)
theorem ok_subTree_45 : treeCheck subTree_45 7360 7680 6656 7168 = true := by decide +kernel
def subTree_46 : BTree := .splitA 7040 (.splitX 7680 (.splitA 6720 (.splitX 7424 (.splitA 6560 (.splitX 7296 (.leaf 2) (.leaf 2)) (.leaf 2)) (.leaf 2)) (.splitX 7424 (.leaf 2) (.leaf 1))) (.leaf 1)) (.splitX 7680 (.splitA 7360 (.leaf 2) (.leaf 1)) (.leaf 1))
theorem ok_subTree_46 : treeCheck subTree_46 6400 7680 7168 8192 = true := by decide +kernel
def subTree_47 : BTree := .splitA 8320 (.splitX 4608 (.leaf 1) (.splitA 8000 (.leaf 1) (.leaf 1))) (.splitX 4608 (.splitA 8640 (.leaf 1) (.leaf 1)) (.splitA 8640 (.splitX 4864 (.leaf 1) (.leaf 1)) (.leaf 2)))
theorem ok_subTree_47 : treeCheck subTree_47 7680 8960 4096 5120 = true := by decide +kernel
def subTree_48 : BTree := .splitA 8320 (.splitX 5632 (.splitA 8000 (.splitX 5376 (.leaf 1) (.leaf 2)) (.splitX 5376 (.leaf 1) (.leaf 2))) (.splitA 8000 (.splitX 5888 (.splitA 7840 (.leaf 2) (.leaf 2)) (.splitA 7840 (.leaf 2) (.leaf 2))) (.splitX 5888 (.leaf 2) (.leaf 2)))) (.splitX 5632 (.splitA 8640 (.splitX 5376 (.leaf 2) (.leaf 2)) (.leaf 2)) (.splitA 8640 (.leaf 2) (.leaf 2)))
theorem ok_subTree_48 : treeCheck subTree_48 7680 8960 5120 6144 = true := by decide +kernel
def subTree_49 : BTree := .splitX 5120 (.splitA 9600 (.splitX 4608 (.splitA 9280 (.leaf 1) (.leaf 1)) (.leaf 2)) (.leaf 1)) (.splitA 9600 (.leaf 2) (.leaf 1))
theorem ok_subTree_49 : treeCheck subTree_49 8960 10240 4096 6144 = true := by decide +kernel
def subTree_50 : BTree := .splitA 8960 (.splitX 7168 (.splitA 8320 (.splitX 6656 (.splitA 8000 (.splitX 6400 (.splitA 7840 (.leaf 2) (.leaf 2)) (.splitA 7840 (.leaf 2) (.leaf 2))) (.splitX 6400 (.leaf 2) (.leaf 2))) (.splitA 8000 (.leaf 2) (.leaf 1))) (.splitX 6656 (.leaf 2) (.leaf 1))) (.leaf 1)) (.leaf 1)
theorem ok_subTree_50 : treeCheck subTree_50 7680 10240 6144 8192 = true := by decide +kernel
def mainTree : BTree := .splitA 5120 (.splitX 4096 subTree_0 (.splitA 2560 subTree_1 (.splitX 6144 subTree_2 (.splitA 3840 subTree_3 (.splitX 7168 subTree_4 subTree_5))))) (.splitX 4096 (.splitA 7680 subTree_6 subTree_7) (.splitA 7680 (.splitX 6144 (.splitA 6400 subTree_8 (.splitX 5120 subTree_9 (.splitA 7040 subTree_10 subTree_11))) (.splitA 6400 (.splitX 7168 (.splitA 5760 subTree_12 (.splitX 6656 subTree_13 (.splitA 6080 subTree_14 subTree_15))) subTree_16) (.splitX 7168 (.splitA 7040 (.splitX 6656 (.splitA 6720 subTree_17 subTree_18) (.splitA 6720 (.splitX 6912 (.splitA 6560 subTree_19 (.splitX 6784 subTree_20 (.splitA 6640 subTree_21 subTree_22))) (.splitA 6560 subTree_23 subTree_24)) (.splitX 6912 (.splitA 6880 (.splitX 6784 subTree_25 (.splitA 6800 (.splitX 6848 (.splitA 6760 subTree_26 (.splitX 6816 subTree_27 (.splitA 6780 subTree_28 subTree_29))) (.splitA 6760 subTree_30 subTree_31)) (.splitX 6848 (.splitA 6840 subTree_32 (.splitX 6816 subTree_33 subTree_34)) subTree_35))) (.splitX 6784 (.splitA 6960 subTree_36 subTree_37) (.splitA 6960 (.splitX 6848 subTree_38 subTree_39) subTree_40))) subTree_41))) (.splitX 6656 (.splitA 7360 subTree_42 subTree_43) (.splitA 7360 subTree_44 subTree_45))) subTree_46))) (.splitX 6144 (.splitA 8960 (.splitX 5120 subTree_47 subTree_48) subTree_49) subTree_50)))

theorem mainTree_ok : treeCheck mainTree 0 10240 0 8192 = true := by
  simp only [mainTree, treeCheck, ok_subTree_0, ok_subTree_1, ok_subTree_2, ok_subTree_3, ok_subTree_4, ok_subTree_5, ok_subTree_6, ok_subTree_7, ok_subTree_8, ok_subTree_9, ok_subTree_10, ok_subTree_11, ok_subTree_12, ok_subTree_13, ok_subTree_14, ok_subTree_15, ok_subTree_16, ok_subTree_17, ok_subTree_18, ok_subTree_19, ok_subTree_20, ok_subTree_21, ok_subTree_22, ok_subTree_23, ok_subTree_24, ok_subTree_25, ok_subTree_26, ok_subTree_27, ok_subTree_28, ok_subTree_29, ok_subTree_30, ok_subTree_31, ok_subTree_32, ok_subTree_33, ok_subTree_34, ok_subTree_35, ok_subTree_36, ok_subTree_37, ok_subTree_38, ok_subTree_39, ok_subTree_40, ok_subTree_41, ok_subTree_42, ok_subTree_43, ok_subTree_44, ok_subTree_45, ok_subTree_46, ok_subTree_47, ok_subTree_48, ok_subTree_49, ok_subTree_50]
  decide +kernel


end Sphere.Work.M436
