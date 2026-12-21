module
public import SP03.TriangleSparse

/-! Certificates for the sixteen singleton patterns. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift

namespace SparseTable
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
def L0 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 500 713 591 397 619 326 715 858 0)
  (nine 447 726 548 83 43 773 308 43 0)
  (nine 566 287 324 389 382 926 991 382 0)
  (nine 917 180 336 154 19 723 716 52 0)
  (nine 476 486 927 958 472 383 156 389 0)
  (nine 114 416 642 42 739 931 333 748 0)
  (nine 550 550 642 640 159 639 637 159 72)
)
theorem eq0 : L0 * mat (sparseChart (0,0) (0,0)) (sparseData sample (0,0) (0,0)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok0 : (elim (sparseChart (0,0) (0,0)) (sparseData sample (0,0) (0,0)) L0).ok := by
  decide +kernel

def L1 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 97 261 198 116 984 359 884 163 0)
  (nine 158 558 980 248 712 803 526 297 0)
  (nine 838 887 134 477 537 761 418 472 0)
  (nine 703 810 23 360 1001 459 748 526 0)
  (nine 422 963 126 928 809 376 538 33 0)
  (nine 1001 735 488 663 927 921 573 851 0)
  (nine 170 839 501 797 434 895 599 575 352)
)
theorem eq1 : L1 * mat (sparseChart (0,0) (0,1)) (sparseData sample (0,0) (0,1)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok1 : (elim (sparseChart (0,0) (0,1)) (sparseData sample (0,0) (0,1)) L1).ok := by
  decide +kernel

def L2 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 544 851 106 900 989 332 608 948 0)
  (nine 34 925 861 57 66 606 198 66 0)
  (nine 118 214 131 120 814 532 488 814 0)
  (nine 425 80 189 234 802 890 475 110 0)
  (nine 185 312 149 731 634 150 919 404 0)
  (nine 333 901 98 794 229 197 505 648 0)
  (nine 917 462 0 0 0 0 0 0 271)
)
theorem eq2 : L2 * mat (sparseChart (0,0) (1,0)) (sparseData sample (0,0) (1,0)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok2 : (elim (sparseChart (0,0) (1,0)) (sparseData sample (0,0) (1,0)) L2).ok := by
  decide +kernel

def L3 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 78 629 250 112 289 340 366 925 0)
  (nine 679 231 87 378 597 207 84 412 0)
  (nine 655 278 916 506 783 863 745 226 0)
  (nine 710 657 444 433 820 42 615 322 0)
  (nine 639 349 783 87 738 845 49 88 0)
  (nine 410 212 604 989 561 170 295 15 0)
  (nine 589 201 0 0 0 0 0 0 487)
)
theorem eq3 : L3 * mat (sparseChart (0,0) (1,1)) (sparseData sample (0,0) (1,1)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok3 : (elim (sparseChart (0,0) (1,1)) (sparseData sample (0,0) (1,1)) L3).ok := by
  decide +kernel

def L4 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 773 347 268 941 364 745 245 48 0)
  (nine 312 404 565 956 165 908 517 844 0)
  (nine 399 317 48 605 560 53 505 449 0)
  (nine 427 789 22 898 60 871 151 392 0)
  (nine 253 373 71 792 390 112 477 530 0)
  (nine 473 156 388 519 783 318 287 676 0)
  (nine 409 600 250 82 226 234 402 783 920)
)
theorem eq4 : L4 * mat (sparseChart (0,1) (0,0)) (sparseData sample (0,1) (0,0)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok4 : (elim (sparseChart (0,1) (0,0)) (sparseData sample (0,1) (0,0)) L4).ok := by
  decide +kernel

def L5 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 677 828 481 395 141 139 73 777 0)
  (nine 457 736 876 239 798 916 279 798 0)
  (nine 491 212 595 723 878 770 898 878 0)
  (nine 121 617 16 783 913 311 98 352 0)
  (nine 304 349 929 141 551 748 930 334 0)
  (nine 709 146 97 774 427 435 665 116 0)
  (nine 338 338 882 39 981 904 61 981 686)
)
theorem eq5 : L5 * mat (sparseChart (0,1) (0,1)) (sparseData sample (0,1) (0,1)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok5 : (elim (sparseChart (0,1) (0,1)) (sparseData sample (0,1) (0,1)) L5).ok := by
  decide +kernel

def L6 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 865 731 500 714 214 465 8 278 0)
  (nine 960 983 642 45 412 627 794 597 0)
  (nine 872 830 679 113 226 43 400 783 0)
  (nine 874 960 589 46 466 499 512 639 0)
  (nine 11 715 437 213 403 490 616 217 0)
  (nine 463 975 141 835 694 866 422 34 0)
  (nine 853 17 0 0 0 0 0 0 498)
)
theorem eq6 : L6 * mat (sparseChart (0,1) (1,0)) (sparseData sample (0,1) (1,0)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok6 : (elim (sparseChart (0,1) (1,0)) (sparseData sample (0,1) (1,0)) L6).ok := by
  decide +kernel

def L7 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 636 434 626 671 919 849 79 842 0)
  (nine 225 251 190 223 943 539 437 943 0)
  (nine 502 523 174 19 195 356 808 195 0)
  (nine 253 996 967 503 928 95 363 446 0)
  (nine 991 873 32 36 935 747 369 395 0)
  (nine 989 978 676 889 583 392 643 84 0)
  (nine 268 58 0 0 0 0 0 0 746)
)
theorem eq7 : L7 * mat (sparseChart (0,1) (1,1)) (sparseData sample (0,1) (1,1)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok7 : (elim (sparseChart (0,1) (1,1)) (sparseData sample (0,1) (1,1)) L7).ok := by
  decide +kernel

def L8 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 39 848 247 645 512 83 73 627 0)
  (nine 862 803 761 631 66 142 525 66 0)
  (nine 741 266 803 16 814 568 378 814 0)
  (nine 714 522 697 566 734 821 17 768 0)
  (nine 262 695 658 918 128 273 775 409 0)
  (nine 177 120 311 710 853 873 120 942 0)
  (nine 1 324 0 0 0 0 0 0 688)
)
theorem eq8 : L8 * mat (sparseChart (1,0) (0,0)) (sparseData sample (1,0) (0,0)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok8 : (elim (sparseChart (1,0) (0,0)) (sparseData sample (1,0) (0,0)) L8).ok := by
  decide +kernel

def L9 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 557 959 324 95 576 229 629 801 0)
  (nine 47 274 525 892 597 982 574 412 0)
  (nine 918 217 989 377 783 343 995 226 0)
  (nine 62 857 541 87 177 232 320 600 0)
  (nine 768 115 76 669 700 986 351 532 0)
  (nine 266 114 351 187 624 835 599 559 0)
  (nine 678 353 0 0 0 0 0 0 785)
)
theorem eq9 : L9 * mat (sparseChart (1,0) (0,1)) (sparseData sample (1,0) (0,1)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok9 : (elim (sparseChart (1,0) (0,1)) (sparseData sample (1,0) (0,1)) L9).ok := by
  decide +kernel

def L10 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 451 624 658 831 960 54 56 937 0)
  (nine 911 181 718 275 977 975 50 977 0)
  (nine 542 263 734 635 786 924 734 786 0)
  (nine 356 191 334 201 61 942 80 762 0)
  (nine 530 762 379 198 542 144 822 817 0)
  (nine 963 1007 884 822 385 766 569 854 0)
  (nine 35 35 888 683 588 568 888 588 383)
)
theorem eq10 : L10 * mat (sparseChart (1,0) (1,0)) (sparseData sample (1,0) (1,0)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok10 : (elim (sparseChart (1,0) (1,0)) (sparseData sample (1,0) (1,0)) L10).ok := by
  decide +kernel

def L11 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 536 422 413 340 309 819 312 375 0)
  (nine 943 782 904 324 520 975 253 489 0)
  (nine 530 186 435 913 273 663 685 736 0)
  (nine 276 925 659 71 388 113 1004 547 0)
  (nine 322 744 574 897 468 300 835 470 0)
  (nine 619 431 955 945 844 184 333 701 0)
  (nine 710 299 683 399 32 366 716 977 517)
)
theorem eq11 : L11 * mat (sparseChart (1,0) (1,1)) (sparseData sample (1,0) (1,1)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok11 : (elim (sparseChart (1,0) (1,1)) (sparseData sample (1,0) (1,1)) L11).ok := by
  decide +kernel

def L12 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 804 113 761 98 434 234 848 783 0)
  (nine 135 549 197 744 412 753 821 597 0)
  (nine 804 113 529 875 226 234 848 783 0)
  (nine 376 172 444 801 232 757 251 321 0)
  (nine 334 168 639 618 863 549 282 634 0)
  (nine 406 794 454 260 719 315 64 860 0)
  (nine 58 938 0 0 0 0 0 0 591)
)
theorem eq12 : L12 * mat (sparseChart (1,1) (0,0)) (sparseData sample (1,1) (0,0)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok12 : (elim (sparseChart (1,1) (0,0)) (sparseData sample (1,1) (0,0)) L12).ok := by
  decide +kernel

def L13 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 413 403 510 498 764 182 904 923 0)
  (nine 934 924 611 929 943 703 225 943 0)
  (nine 272 669 123 868 195 479 461 195 0)
  (nine 798 213 570 794 201 745 618 535 0)
  (nine 524 779 483 754 168 77 72 895 0)
  (nine 392 981 593 33 2 660 579 176 0)
  (nine 671 469 0 0 0 0 0 0 535)
)
theorem eq13 : L13 * mat (sparseChart (1,1) (0,1)) (sparseData sample (1,1) (0,1)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok13 : (elim (sparseChart (1,1) (0,1)) (sparseData sample (1,1) (0,1)) L13).ok := by
  decide +kernel

def L14 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 992 725 601 646 987 3 289 205 0)
  (nine 89 627 446 471 212 727 190 797 0)
  (nine 918 807 177 199 980 847 538 29 0)
  (nine 18 581 991 533 919 531 703 970 0)
  (nine 618 406 649 732 503 69 593 679 0)
  (nine 700 588 930 41 614 240 98 883 0)
  (nine 951 58 129 812 338 566 375 671 637)
)
theorem eq14 : L14 * mat (sparseChart (1,1) (1,0)) (sparseData sample (1,1) (1,0)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok14 : (elim (sparseChart (1,1) (1,0)) (sparseData sample (1,1) (1,0)) L14).ok := by
  decide +kernel

def L15 : Sq E K := of (nine
  (nine 1 0 0 0 0 0 0 0 0)
  (nine 0 1 0 0 0 0 0 0 0)
  (nine 345 67 948 257 994 583 1001 68 0)
  (nine 357 636 189 527 460 274 19 460 0)
  (nine 655 376 919 680 948 946 482 948 0)
  (nine 60 191 52 823 906 233 876 626 0)
  (nine 855 185 804 944 577 41 375 344 0)
  (nine 237 391 397 792 48 49 631 186 0)
  (nine 393 393 448 539 57 919 112 57 549)
)
theorem eq15 : L15 * mat (sparseChart (1,1) (1,1)) (sparseData sample (1,1) (1,1)) = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,Matrix.one_apply]
  decide +kernel
theorem ok15 : (elim (sparseChart (1,1) (1,1)) (sparseData sample (1,1) (1,1)) L15).ok := by
  decide +kernel

end SparseTable

end SP03.Triple.Triangle
