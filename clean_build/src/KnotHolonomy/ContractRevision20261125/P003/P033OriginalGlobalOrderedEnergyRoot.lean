import KnotHolonomy.P002I02.OriginalActualQuotients

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 80000

open Set Function Filter MeasureTheory
open scoped Topology ENNReal ContDiff BigOperators InnerProductSpace
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeFiniteJets NativeTargetJets NativeExteriorJets

namespace KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}

attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

abbrev originalOrderedEnergyRoot
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (q m : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (s : NativeCompactCore.Core (originalNativeAtlas S)
      (fun k => NativeOrdered 4 q (OriginalNativeColour S k)) Rq.toNativeLinearTransport) :
    Completion.Ambient d → ℝ :=
  fun y => Real.sqrt (OriginalActualQuotients.pairingField S hS L m (R := Rq) s s y)

section NormSquared
variable {B F : Type*} [MeasurableSpace B] [NormedAddCommGroup F] (μ : Measure B)

private theorem lp_norm_sq_eq_integral (u : Lp F 2 μ) : ‖u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  have hi : 0 ≤ ∫ x, ‖u x‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [Lp.norm_def, (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hi _), ← Real.rpow_natCast, ← Real.rpow_mul hi]
  norm_num

end NormSquared

theorem originalOrderedEnergyRoot_memLp_normSq
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (q m : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (s : NativeCompactCore.Core (originalNativeAtlas S)
      (fun k => NativeOrdered 4 q (OriginalNativeColour S k)) Rq.toNativeLinearTransport) :
    let f := originalOrderedEnergyRoot S hS L q m Rq s
    let μ := originalFullMeasure S
    Continuous f ∧ HasCompactSupport f ∧ MemLp f 2 μ ∧
      ((eLpNorm f 2 μ).toReal)^2 =
      (∫ y, OriginalActualQuotients.pairingField S hS L m (R := Rq) s s y ∂μ) := by
  intro f μ
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  letI : IsFiniteMeasureOnCompacts μ := originalFullMeasure_finiteOnCompacts S hS
  let C := originalNativeConnection S hS
  let g := originalNativeMetric S hS
  let F := OriginalActualQuotients.pairingField S hS L m (R := Rq) s s
  have hF : Continuous F ∧ HasCompactSupport F ∧ Integrable F μ ∧
      ∀ i x, x ∈ (originalNativeAtlas S).domain i →
        F ((originalNativeAtlas S).projection i x) = nativeJetPairing C g s s m i x :=
    globalJetPairingField_spec (R := Rq) L C g
      (originalNativeConnection_colour_smooth S hS)
      (originalNativeConnection_tangent_smooth S hS)
      (originalNativeConnection_firstArrow S hS) m μ s s
  have hpos : ∀ y, 0 ≤ F y :=
    globalJetPairingField_nonneg (R := Rq) L C g
      (originalNativeConnection_colour_smooth S hS)
      (originalNativeConnection_tangent_smooth S hS)
      (originalNativeConnection_firstArrow S hS) m μ s
  have hf : Continuous f := Real.continuous_sqrt.comp hF.1
  have hsupp : HasCompactSupport f := by
    apply HasCompactSupport.intro (show IsCompact (tsupport F) from hF.2.1)
    intro y hy
    have hz : F y = 0 := by
      by_contra hn
      exact hy (subset_tsupport F hn)
    change Real.sqrt (F y) = 0
    simp only [hz,Real.sqrt_zero]
  have hMem : MemLp f 2 μ := hf.memLp_of_hasCompactSupport hsupp
  refine ⟨hf,hsupp,hMem,?_⟩
  let U : Lp ℝ 2 μ := hMem.toLp f
  have hRep : (fun y => U y) =ᵐ[μ] f := hMem.coeFn_toLp
  have hN : (eLpNorm f 2 μ).toReal = ‖U‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae hRep]
  change ((eLpNorm f 2 μ).toReal)^2 = ∫ y, F y ∂μ
  rw [hN,lp_norm_sq_eq_integral μ U]
  apply integral_congr_ae
  filter_upwards [hRep] with y hy
  rw [hy,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f y from Real.sqrt_nonneg _)]
  exact Real.sq_sqrt (hpos y)


theorem originalOrderedEnergyRoot_absSub_le
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (L : NativeAtlasLaws (originalNativeAtlas S)) (q m : ℕ)
    (Rq : NativeOrderedTensorData (originalNativeAtlas S) (OriginalNativeColour S)
      (originalNativeAdjoint S) q)
    (s t : NativeCompactCore.Core (originalNativeAtlas S)
      (fun k => NativeOrdered 4 q (OriginalNativeColour S k)) Rq.toNativeLinearTransport)
    (y : Completion.Ambient d) :
    |originalOrderedEnergyRoot S hS L q m Rq s y -
        originalOrderedEnergyRoot S hS L q m Rq t y| ≤
      originalOrderedEnergyRoot S hS L q m Rq (s - t) y := by
  letI : T2Space (Completion.Ambient d) := S.completion.ambientT2
  let μ := originalFullMeasure S
  letI : IsFiniteMeasureOnCompacts μ := originalFullMeasure_finiteOnCompacts S hS
  let C := originalNativeConnection S hS
  let g := originalNativeMetric S hS
  let hA := originalNativeConnection_colour_smooth S hS
  let hΓ := originalNativeConnection_tangent_smooth S hS
  let hCov := originalNativeConnection_firstArrow S hS
  let V := NativeCompactCore.Core (originalNativeAtlas S)
    (fun k => NativeOrdered 4 q (OriginalNativeColour S k)) Rq.toNativeLinearTransport
  let F (a b : V) := OriginalActualQuotients.pairingField S hS L m (R := Rq) a b
  let P : PreInnerProductSpace.Core ℝ V :=
    { inner := fun a b => F a b y
      conj_inner_symm := by
        intro a b
        change F b a y = F a b y
        exact congrFun (globalJetPairingField_comm (R := Rq) L C g hA hΓ hCov m μ b a) y
      re_inner_nonneg := by
        intro a
        change 0 ≤ F a a y
        exact globalJetPairingField_nonneg (R := Rq) L C g hA hΓ hCov m μ a y
      add_left := by
        intro a b z
        change F (a + b) z y = F a z y + F b z y
        exact congrFun (globalJetPairingField_add (R := Rq) L C g hA hΓ hCov m μ a b z) y
      smul_left := by
        intro a b r
        change F (r • a) b y = r * F a b y
        exact congrFun (globalJetPairingField_smul (R := Rq) L C g hA hΓ hCov m μ r a b) y }
  letI : PreInnerProductSpace.Core ℝ V := P
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)
  have hroot (a : V) : originalOrderedEnergyRoot S hS L q m Rq a y = ‖a‖ := by
    have hsq : ‖a‖ ^ 2 = F a a y := by
      change constructedSeminorm P a ^ 2 = P.inner a a
      exact constructedSeminorm_sq P a
    change Real.sqrt (F a a y) = ‖a‖
    rw [← hsq,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)]
  rw [hroot s,hroot t,hroot (s-t)]
  exact abs_norm_sub_norm_le s t


end KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot

#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot.originalOrderedEnergyRoot
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot.originalOrderedEnergyRoot
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot.originalOrderedEnergyRoot_absSub_le
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot.originalOrderedEnergyRoot_absSub_le
#check KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot.originalOrderedEnergyRoot_memLp_normSq
#print axioms KnotHolonomy.ContractRevision20261125.P003.P033OriginalGlobalOrderedEnergyRoot.originalOrderedEnergyRoot_memLp_normSq
