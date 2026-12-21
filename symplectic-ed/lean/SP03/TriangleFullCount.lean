module
public import SP03.TriangleAll

/-! The full-support certificate and upper bound. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


def fullL : Sq (C×C) K := of (big
  (big 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
  (big 0 1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)
  (big 291 155 481 608 174 789 456 258 465 483 856 68 963 431 377 594 613 66 997 308 780 77)
  (big 391 866 31 4 22 733 301 323 707 543 597 250 340 686 776 355 78 567 337 732 57 340)
  (big 114 651 540 407 540 760 755 951 860 725 529 142 753 754 283 115 294 614 158 468 508 490)
  (big 113 117 599 514 715 282 644 922 966 652 419 714 102 821 461 61 803 953 883 230 427 453)
  (big 827 366 805 714 224 319 121 739 868 664 921 422 76 822 619 655 806 765 202 616 62 134)
  (big 112 835 238 820 226 122 938 24 994 236 79 189 732 142 236 743 524 543 648 716 559 707)
  (big 185 434 430 802 471 478 914 417 270 146 638 447 888 457 891 289 950 76 949 694 982 198)
  (big 119 524 447 97 495 767 484 751 936 321 759 855 771 207 537 212 980 910 12 645 835 159)
  (big 80 136 560 791 417 758 468 710 167 416 417 916 276 659 911 762 29 63 465 777 289 72)
  (big 406 14 237 744 441 64 625 1 403 775 580 829 146 602 99 277 324 939 5 527 914 681)
  (big 712 517 949 349 988 432 717 570 898 65 641 291 121 515 302 375 520 597 681 523 322 278)
  (big 749 575 941 459 690 657 163 135 298 915 189 420 223 787 151 887 395 68 99 569 503 600)
  (big 637 491 1007 999 34 670 499 521 522 752 422 449 810 632 291 862 578 972 331 918 654 713)
  (big 390 771 897 543 306 571 840 472 256 583 305 812 178 35 22 631 318 488 144 644 483 834)
  (big 758 140 256 519 513 883 508 83 755 644 315 755 329 356 102 472 311 552 278 114 341 561)
  (big 102 263 424 444 95 768 693 738 376 402 995 689 714 244 521 526 990 874 532 64 46 777)
  (big 982 721 129 367 515 400 542 451 501 446 131 610 319 880 556 294 114 394 848 899 316 821)
  (big 1007 652 102 382 442 626 360 79 45 669 911 980 320 299 214 713 715 24 548 150 925 433)
  (big 545 510 41 400 24 298 252 272 744 621 880 320 581 658 3 421 247 152 319 735 731 754)
  (big 604 198 278 802 225 335 330 4 565 310 22 2 107 448 794 796 779 747 431 515 369 797)
)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem fullInv : fullL * mat allConfig.chart allData = 1 := by
  apply Matrix.ext
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_three,
    Fintype.sum_prod_type,sum_bit,Matrix.one_apply]
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem fullOk : (elim allConfig.chart allData fullL).ok := by decide +kernel

theorem full_count (s : Place) : Nat.card (Part s full) ≤ 64 := by
  obtain ⟨c,v,h⟩ := all_rule s
  apply sub_count (Q:=fun x => full x ∧ allConfig.rule x c) (fun X z t => ⟨t,h X z⟩)
  exact bound (four v fullInv fullOk) _ sign4 allConfig.tri
    (fun _ k t => Config.valid s.indep k allGood (on_full t.1) t.2)
    (fun _ _ a b => all_same a.1 b.1 a.2 b.2)

end SP03.Triple.Triangle
