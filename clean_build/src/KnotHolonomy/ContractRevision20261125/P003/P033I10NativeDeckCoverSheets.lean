import KnotHolonomy.P002I02.OriginalNativeDeck

/-! The exact original four-dimensional integer rotation has free cyclic
orbits off the axis. Branch sheets of the original uniformizer are disjoint. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 300000

open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261125.P003.P033I10NativeDeckCoverSheets
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.Development.SingularAnalysis
open KnotHolonomy.P002I02

private theorem originalDeckCircle_injective (nu : ℕ) (hnu : 0 < nu) :
    Function.Injective (originalZModDeckCircle nu) := by
  letI : NeZero nu := ⟨Nat.ne_of_gt hnu⟩
  have hn : (0 : ℝ) < (nu : ℝ) := Nat.cast_pos.mpr hnu
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  let theta (g : ZMod nu) : ℝ := 2 * Real.pi * (g.val : ℝ) / (nu : ℝ)
  have htheta (g : ZMod nu) : originalZModDeckCircle nu g = Circle.exp (theta g) := by
    have hc : ((g.val : ℤ) : ZMod nu) = g := by
      simpa only [Int.cast_natCast] using ZMod.natCast_zmod_val g
    calc
      _ = originalZModDeckCircle nu ((g.val : ℤ) : ZMod nu) :=
        congrArg (originalZModDeckCircle nu) hc.symm
      _ = _ := by rw [originalZModDeckCircle_intCast]; simp [ASDAdjoint.deckCircle, theta]
  have hb (g : ZMod nu) : 0 ≤ theta g ∧ theta g < 2 * Real.pi := by
    have hv : (g.val : ℝ) < (nu : ℝ) := by exact_mod_cast ZMod.val_lt g
    constructor
    · dsimp [theta]; positivity
    · apply (div_lt_iff₀ hn).mpr
      exact mul_lt_mul_of_pos_left hv hp
  intro g k h
  rw [htheta, htheta] at h
  have he : Circle.exp (theta g - theta k) = 1 := by
    rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_neg, h]
    simp
  obtain ⟨j, hj⟩ := Circle.exp_eq_one.mp he
  have hj0 : j = 0 := by
    by_contra hnz
    rcases lt_or_gt_of_ne hnz with hm|hm
    · have hr : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have hov := mul_le_mul_of_nonneg_right hr hp.le
      linarith [(hb g).1, (hb k).2]
    · have hr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 1 ≤ j by omega)
      have hov := mul_le_mul_of_nonneg_right hr hp.le
      linarith [(hb g).2, (hb k).1]
  simp only [hj0, Int.cast_zero, zero_mul] at hj
  have ht : theta g = theta k := sub_eq_zero.mp hj
  have hm := congrArg (fun z : ℝ => z * (nu : ℝ)) ht
  have hmul : 2 * Real.pi * (g.val : ℝ) = 2 * Real.pi * (k.val : ℝ) := by
    simpa only [theta, div_mul_cancel₀ _ (ne_of_gt hn)] using hm
  have hv := mul_left_cancel₀ (ne_of_gt hp) hmul
  apply ZMod.val_injective
  exact_mod_cast hv

theorem originalNativeDeckLinear_apply_injective_of_offAxis (nu : ℕ) (hnu : 0 < nu)
    (x : Model 4) (hx : ASDGeometry.normalProjection x ≠ 0) :
    Function.Injective (fun k : ZMod nu => originalNativeDeckLinear nu k x) := by
  intro g h he
  have hr := congrArg (fun z : Model 4 => (originalNormalSplit z).2) he
  change (originalNormalSplit (originalFullRotation (originalZModDeckCircle nu g) x)).2 =
    (originalNormalSplit (originalFullRotation (originalZModDeckCircle nu h) x)).2 at hr
  rw [originalNormalSplit_fullRotation, originalNormalSplit_fullRotation] at hr
  have hc := congrArg KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM hr
  change KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM
      (CompatibleCover.normalRotation (originalZModDeckCircle nu g) (ASDGeometry.normalProjection x)) =
    KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM
      (CompatibleCover.normalRotation (originalZModDeckCircle nu h) (ASDGeometry.normalProjection x)) at hc
  rw [CompatibleCover.normalRotation_complex, CompatibleCover.normalRotation_complex] at hc
  have hz : KnotHolonomy.Dots.Development.ReferenceConnection.normalComplexCLM (ASDGeometry.normalProjection x) ≠ 0 := by
    intro hz
    apply hx
    apply CompatibleCover.normalComplexCLM_injective
    rw [hz, map_zero]
  apply originalDeckCircle_injective nu hnu
  apply Subtype.ext
  exact mul_right_cancel₀ hz hc

theorem originalUniformizingCoordinates_existsUnique_deck (nu : ℕ) (hnu : 0 < nu)
    (x y : Model 4) (hx : ASDGeometry.normalProjection x ≠ 0) :
    ASDGeometry.normalUniformizingCoordinates nu x = ASDGeometry.normalUniformizingCoordinates nu y ↔
      ∃! k : ZMod nu, originalNativeDeckLinear nu k x = y := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (originalUniformizingCoordinates_fibres hnu x y).mp h
    refine ⟨k,hk,?_⟩
    intro j hj
    exact originalNativeDeckLinear_apply_injective_of_offAxis nu hnu x hx (hj.trans hk.symm)
  · rintro ⟨k,hk,_⟩
    exact (originalUniformizingCoordinates_fibres hnu x y).mpr ⟨k,hk⟩

theorem originalNativeCoverSheets_partition (nu : ℕ) (hnu : 0 < nu)
    (l : OpenPartialHomeomorph (Model 4) (Model 4))
    (he : Set.EqOn l (ASDGeometry.normalUniformizingCoordinates nu) l.source)
    (hAway : ∀ x ∈ l.source, ASDGeometry.normalProjection x ≠ 0) :
    (Pairwise (Disjoint on fun k : ZMod nu => originalNativeDeckLinear nu k '' l.source)) ∧
    (∀ k : ZMod nu, IsOpen (originalNativeDeckLinear nu k '' l.source)) ∧
    (⋃ k : ZMod nu, originalNativeDeckLinear nu k '' l.source) =
      ASDGeometry.normalUniformizingCoordinates nu ⁻¹' l.target := by
  let U := ASDGeometry.normalUniformizingCoordinates nu
  constructor
  · intro g h hne
    change Disjoint (originalNativeDeckLinear nu g '' l.source) (originalNativeDeckLinear nu h '' l.source)
    rw [Set.disjoint_left]
    intro z
    rintro ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
    have hc : U x = U y := by
      calc
        _ = U (originalNativeDeckLinear nu g x) :=
          (originalNativeDeckLinear_uniformizingCoordinates nu g x).symm
        _ = U (originalNativeDeckLinear nu h y) := congrArg U (hxz.trans hyz.symm)
        _ = _ := originalNativeDeckLinear_uniformizingCoordinates nu h y
    have hxy : x = y := l.injOn hx hy ((he hx).trans (hc.trans (he hy).symm))
    subst y
    exact hne (originalNativeDeckLinear_apply_injective_of_offAxis nu hnu x (hAway x hx)
      (hxz.trans hyz.symm))
  constructor
  · intro k
    exact (originalNativeDeckLinear nu k).toHomeomorph.isOpenMap _ l.open_source
  · ext y
    constructor
    · intro hy
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hy
      obtain ⟨x,hx,rfl⟩ := hk
      change ASDGeometry.normalUniformizingCoordinates nu (originalNativeDeckLinear nu k x) ∈ l.target
      rw [originalNativeDeckLinear_uniformizingCoordinates, ← he hx]
      exact l.map_source hx
    · intro hy
      change U y ∈ l.target at hy
      let x := l.symm (U y)
      have hx : x ∈ l.source := l.map_target hy
      have hxy : U x = U y := (he hx).symm.trans (l.right_inv hy)
      obtain ⟨k,hk⟩ := (originalUniformizingCoordinates_fibres hnu x y).mp hxy
      exact Set.mem_iUnion.mpr ⟨k,x,hx,hk⟩

end KnotHolonomy.ContractRevision20261125.P003.P033I10NativeDeckCoverSheets
