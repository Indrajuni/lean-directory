import Geppetto

open LeanSVM LeanSVM.Verify

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- numeric bounds in Nat
  have n8 : (8 : UInt64).toNat = 8 := rfl
  have n40 : (40 : UInt64).toNat = 40 := rfl
  have n72 : (72 : UInt64).toNat = 72 := rfl
  have n96 : (96 : UInt64).toNat = 96 := rfl
  have n48 : (48 : UInt64).toNat = 48 := rfl
  have n56 : (56 : UInt64).toNat = 56 := rfl
  have n64 : (64 : UInt64).toNat = 64 := rfl
  have n80 : (80 : UInt64).toNat = 80 := rfl
  have n88 : (88 : UInt64).toNat = 88 := rfl
  have ht : target.toNat ≤ 0xFFFFFFFFFFFFFF00 := htgt
  have hr : (recipient + 72).toNat ≤ 0xFFFFFFFFFFFFFFF7 := hrec
  -- address normal forms
  have e40 : target + ABI.accOwnerOffset = target + 40 := rfl
  have e72 : target + ABI.accLamportsOffset = target + 72 := rfl
  have e80 : target + ABI.accDataLenOffset = target + 80 := rfl
  have e88 : target + ABI.accDataOffset = target + 88 := rfl
  have er72 : recipient + ABI.accLamportsOffset = recipient + 72 := rfl
  -- toNat of target+off (no wrap)
  have tNat : ∀ off : UInt64, off.toNat ≤ 96 → (target + off).toNat = target.toNat + off.toNat := by
    intro off hoff
    rw [UInt64.toNat_add]
    rw [Nat.mod_eq_of_lt]
    have : (0xFFFFFFFFFFFFFF00 : Nat) + 96 < 2 ^ 64 := by decide
    omega
  have rNat : (recipient + 72).toNat = recipient.toNat + 72 ∨ recipient.toNat + 72 ≥ 2 ^ 64 := by
    by_cases hc : recipient.toNat + 72 < 2 ^ 64
    · left
      rw [UInt64.toNat_add]
      rw [n72, Nat.mod_eq_of_lt (by omega : recipient.toNat + 72 < 2 ^ 64)]
    · right; omega
  -- disjointness in Nat: recipient word vs target 40..96
  have hdisjNat : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj with hd | hd
    · left
      have h1 : (recipient + 72 + 8).toNat ≤ (target + 40).toNat := hd
      rw [tNat 40 (by omega)] at h1
      rw [n40] at h1
      have h2 : (recipient + 72 + 8).toNat = (recipient + 72).toNat + 8 ∨
          (recipient + 72).toNat + 8 ≥ 2 ^ 64 := by
        by_cases hc : (recipient + 72).toNat + 8 < 2 ^ 64
        · left
          rw [UInt64.toNat_add, n8, Nat.mod_eq_of_lt (by omega)]
        · right; omega
      rcases h2 with h2 | h2
      · omega
      · omega
    · right
      have h1 : (target + 88 + 8).toNat ≤ (recipient + 72).toNat := hd
      have h2 : target + 88 + 8 = target + 96 := by
        rw [UInt64.add_assoc]
        rfl
      rw [h2, tNat 96 (by omega), n96] at h1
      omega
  -- unfold close, extract final state equation
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    have hsw1 : sw1 = s := ((Geppetto.Verify.requireWritable_ok_iff target _ s sw1).mp hw1).1
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      have hsw2 : sw2 = s := ((Geppetto.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2).1
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            have hspec := (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd
            obtain ⟨hnoov, hnewRec, hnewNat, hsadd⟩ := hspec
            rw [hsadd] at h
            -- remaining: pure writes
            unfold LeanSVM.AccountView.setLamports LeanSVM.AccountView.dataLen
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr
              LeanSVM.rawStoreU64 LeanSVM.rawLoadU64 at h
            dsimp only [bind, SolanaM.bind, SolanaM.pure] at h
            have rd : ∀ (st : SvmState) (a b v : UInt64), a.toNat + 8 ≤ 2 ^ 64 →
                b.toNat + 8 ≤ 2 ^ 64 → (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
                (st.writeU64 a v).readU64 b = st.readU64 b :=
              fun st a b v ha hb hd => readU64_writeU64_disjoint_span st a b v ha hb hd
            have memOut : ∀ (st : SvmState) (a x v : UInt64), a.toNat + 8 ≤ 2 ^ 64 →
                ¬ (a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 8) →
                (st.writeU64 a v).mem x = st.mem x :=
              fun st a x v ha hx => mem_writeU64_outside_span st a x v ha
                (fun hin => hx ⟨hin.1, by have h2 := hin.2; omega⟩)
            have memZero : ∀ (st : SvmState) (a x : UInt64), a.toNat + 8 < 2 ^ 64 →
                a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 →
                (st.writeU64 a 0).mem x = 0 :=
              fun st a x ha h1 h2 => LeanSVM.CPI.mem_writeU64_zero_inside st a x ha h1 h2
            have a48 : target + 40 + 8 = target + 48 := by
              rw [UInt64.add_assoc]
              rfl
            have a56 : target + 40 + 16 = target + 56 := by
              rw [UInt64.add_assoc]
              rfl
            have a64 : target + 40 + 24 = target + 64 := by
              rw [UInt64.add_assoc]
              rfl
            by_cases hdlen : 8 ≤ ((s.writeU64 (target + ABI.accLamportsOffset) 0).writeU64
                (recipient + ABI.accLamportsOffset) newRec).readU64 (target + ABI.accDataLenOffset)
            · rw [ite_eq_left hdlen] at h
              simp only [SolanaM.bind] at h
              injection h with _ hs'
              rw [a48, a56, a64] at hs'
              rw [← hs', e72, er72, e80]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [rd _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 64 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 56 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 48 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 48 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 40 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 40 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 80 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 88 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 88 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega),
                SvmState.readU64_writeU64_same]
              · rw [rd _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by omega) (by rw [tNat 64 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by omega) (by rw [tNat 56 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 48 (by omega)]; omega) (by omega) (by rw [tNat 48 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 40 (by omega)]; omega) (by omega) (by rw [tNat 40 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 80 (by omega)]; omega) (by omega) (by rw [tNat 80 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 88 (by omega)]; omega) (by omega) (by rw [tNat 88 (by omega)]; omega),
                SvmState.readU64_writeU64_same]
                exact hnewRec
              · rw [rd _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 64 (by omega), tNat 80 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 56 (by omega), tNat 80 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 48 (by omega)]; omega) (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 48 (by omega), tNat 80 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 40 (by omega)]; omega) (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 40 (by omega), tNat 80 (by omega)]; omega),
                SvmState.readU64_writeU64_same]
              · intro k hk
                rw [e40]
                have hkNat : k.toNat < 32 := hk
                have xNat : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
                  rw [UInt64.toNat_add, tNat 40 (by omega), Nat.mod_eq_of_lt (by omega)]
                  omega
                by_cases hk8 : k.toNat < 8
                · rw [memOut _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 64 (by omega), xNat]; omega),
                    memOut _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 56 (by omega), xNat]; omega),
                    memOut _ _ _ _ (by rw [tNat 48 (by omega)]; omega) (by rw [tNat 48 (by omega), xNat]; omega),
                    memZero _ _ _ (by rw [tNat 40 (by omega)]; omega) (by rw [tNat 40 (by omega), xNat]; omega) (by rw [tNat 40 (by omega), xNat]; omega)]
                · by_cases hk16 : k.toNat < 16
                  · rw [memOut _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 64 (by omega), xNat]; omega),
                    memOut _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 56 (by omega), xNat]; omega),
                    memZero _ _ _ (by rw [tNat 48 (by omega)]; omega) (by rw [tNat 48 (by omega), xNat]; omega) (by rw [tNat 48 (by omega), xNat]; omega)]
                  · by_cases hk24 : k.toNat < 24
                    · rw [memOut _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 64 (by omega), xNat]; omega),
                    memZero _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 56 (by omega), xNat]; omega) (by rw [tNat 56 (by omega), xNat]; omega)]
                    · rw [memZero _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 64 (by omega), xNat]; omega) (by rw [tNat 64 (by omega), xNat]; omega)]
            · rw [ite_eq_right hdlen] at h
              simp only [SolanaM.bind] at h
              injection h with _ hs'
              rw [a48, a56, a64] at hs'
              rw [← hs', e72, er72, e80]
              refine ⟨?_, ?_, ?_, ?_⟩
              · rw [rd _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 64 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 56 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 48 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 48 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 40 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 40 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 80 (by omega), tNat 72 (by omega)]; omega),
                rd _ _ _ _ (by omega) (by rw [tNat 72 (by omega)]; omega) (by rw [tNat 72 (by omega)]; omega),
                SvmState.readU64_writeU64_same]
              · rw [rd _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by omega) (by rw [tNat 64 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by omega) (by rw [tNat 56 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 48 (by omega)]; omega) (by omega) (by rw [tNat 48 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 40 (by omega)]; omega) (by omega) (by rw [tNat 40 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 80 (by omega)]; omega) (by omega) (by rw [tNat 80 (by omega)]; omega),
                SvmState.readU64_writeU64_same]
                exact hnewRec
              · rw [rd _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 64 (by omega), tNat 80 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 56 (by omega), tNat 80 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 48 (by omega)]; omega) (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 48 (by omega), tNat 80 (by omega)]; omega),
                rd _ _ _ _ (by rw [tNat 40 (by omega)]; omega) (by rw [tNat 80 (by omega)]; omega) (by rw [tNat 40 (by omega), tNat 80 (by omega)]; omega),
                SvmState.readU64_writeU64_same]
              · intro k hk
                rw [e40]
                have hkNat : k.toNat < 32 := hk
                have xNat : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
                  rw [UInt64.toNat_add, tNat 40 (by omega), Nat.mod_eq_of_lt (by omega)]
                  omega
                by_cases hk8 : k.toNat < 8
                · rw [memOut _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 64 (by omega), xNat]; omega),
                    memOut _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 56 (by omega), xNat]; omega),
                    memOut _ _ _ _ (by rw [tNat 48 (by omega)]; omega) (by rw [tNat 48 (by omega), xNat]; omega),
                    memZero _ _ _ (by rw [tNat 40 (by omega)]; omega) (by rw [tNat 40 (by omega), xNat]; omega) (by rw [tNat 40 (by omega), xNat]; omega)]
                · by_cases hk16 : k.toNat < 16
                  · rw [memOut _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 64 (by omega), xNat]; omega),
                    memOut _ _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 56 (by omega), xNat]; omega),
                    memZero _ _ _ (by rw [tNat 48 (by omega)]; omega) (by rw [tNat 48 (by omega), xNat]; omega) (by rw [tNat 48 (by omega), xNat]; omega)]
                  · by_cases hk24 : k.toNat < 24
                    · rw [memOut _ _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 64 (by omega), xNat]; omega),
                    memZero _ _ _ (by rw [tNat 56 (by omega)]; omega) (by rw [tNat 56 (by omega), xNat]; omega) (by rw [tNat 56 (by omega), xNat]; omega)]
                    · rw [memZero _ _ _ (by rw [tNat 64 (by omega)]; omega) (by rw [tNat 64 (by omega), xNat]; omega) (by rw [tNat 64 (by omega), xNat]; omega)]
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
