define double @lj_pair_U(double %a0, double %a1, double %a2, double %a3, double %a4, double %a5, double %a6, double %a7) {
bb0:
  %r0 = fsub double %a4, %a7
  %r1 = fsub double %a2, %a5
  %r2 = fsub double %a3, %a6
  %r3 = fmul double %a0, %a0
  %r4 = fmul double %r1, %r1
  %r5 = fmul double %r2, %r2
  %r6 = fadd double %r4, %r5
  %r7 = fmul double %r0, %r0
  %r8 = fadd double %r6, %r7
  %r9 = fdiv double %r3, %r8
  %r10 = fmul double %r9, %r9
  %r11 = fmul double %r10, %r9
  %r12 = fmul double 0x4010000000000000, %a1
  %r13 = fmul double %r11, %r11
  %r14 = fsub double %r13, %r11
  %r15 = fmul double %r12, %r14
  ret double %r15
}
