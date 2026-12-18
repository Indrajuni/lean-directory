import SVM.SBPF.Execute

open SVM.SBPF SVM.SBPF.Memory in
theorem SVM.SBPF.step_ldx_after_stx_same_addr (s : State) (w : Width)
    (dst src dst' src' : Reg) (off off' : Int)
    (notFp : dst' ≠ .r10)
    (writable : s.regions.containsWritable (effectiveAddr (s.regs.get dst) off) w.bytes = true)
    (sameAddr : effectiveAddr (s.regs.get src') off' = effectiveAddr (s.regs.get dst) off) :
    (step (.ldx w dst' src' off') (step (.stx w dst off src) s)).regs.get dst' =
      s.regs.get src % 2 ^ (w.bytes * 8) := by
  -- Writable implies in range for the load check.
  have hRange : s.regions.containsRange (effectiveAddr (s.regs.get dst) off) w.bytes = true := by
    unfold RegionTable.containsWritable at writable
    unfold RegionTable.containsRange
    rw [List.any_eq_true] at writable ⊢
    obtain ⟨r, hr, hp⟩ := writable
    refine ⟨r, hr, ?_⟩
    simp only [Bool.and_eq_true] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  -- The store takes its first branch.
  have hStx : step (.stx w dst off src) s =
      { s with mem := (writeByWidth s.mem (effectiveAddr (s.regs.get dst) off)
          (s.regs.get src % 2 ^ (w.bytes * 8)) w), pc := s.pc + 1 } := by
    simp only [step, writable, ↓reduceIte]
  rw [hStx]
  -- The load then reads the same address (registers/regions unchanged by stx)
  -- and takes its first branch.
  simp only [step, sameAddr, hRange, ↓reduceIte]
  rw [RegFile.get_set_self _ _ _ notFp]
  -- Per-width round trip; U16 is proved from the per-byte lemmas.
  cases w with
  | byte =>
      show readByWidth _ _ .byte = s.regs.get src % 2 ^ (Width.bytes .byte * 8)
      simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU8_writeU8_same _ _ _ (Nat.mod_lt _ (by decide))
  | half =>
      show readByWidth _ _ .half = s.regs.get src % 2 ^ (Width.bytes .half * 8)
      simp only [readByWidth, writeByWidth, Width.bytes]
      unfold readU16
      show (writeU16 s.mem _ _).read _ % 256 +
          (writeU16 s.mem _ _).read (_ + 1) % 256 * 0x100 = _
      rw [writeU16_read_at_0, writeU16_read_at_1]
      have h : s.regs.get src % 2 ^ (2 * 8) < 2 ^ 16 := Nat.mod_lt _ (by decide)
      omega
  | word =>
      show readByWidth _ _ .word = s.regs.get src % 2 ^ (Width.bytes .word * 8)
      simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU32_writeU32_same _ _ _ (Nat.mod_lt _ (by decide))
  | dword =>
      show readByWidth _ _ .dword = s.regs.get src % 2 ^ (Width.bytes .dword * 8)
      simp only [readByWidth, writeByWidth, Width.bytes]
      exact readU64_writeU64_same _ _ _ (Nat.mod_lt _ (by decide))
