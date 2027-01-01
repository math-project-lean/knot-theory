import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14

/- Same GG14 material unit, incremental metric transport proofs. The successful
actual-coordinate Picard prefix is imported unchanged. No flatness, desired
transport solution, or parameter-smoothness hypothesis is added to SOURCE. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.GaugeGeometry
open ASDAdjoint
local instance actualEndNormedGroup : NormedAddCommGroup ActualModelEnd :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance actualEndNormedSpace : NormedSpace ℝ ActualModelEnd :=
  ContinuousLinearMap.toNormedSpace
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega)

/- The transport coefficient retains the original connection's fibre metric
skewness. The minus sign in the transport equation does not change skewness. -/
theorem coordinateCoefficient_skew (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (zt : Model 4 × ℝ)
    (hzt : zt ∈ coordinateParameterDomain S p k) (a b : AdjointModel) :
    inner ℝ (coordinateCoefficient S hS p k zt a) b +
      inner ℝ a (coordinateCoefficient S hS p k zt b) = 0 := by
  have h := actualReferenceCoverCoefficients_skew S hS p
    (coordinatePath zt.1 k zt.2) hzt (EuclideanSpace.basisFun (Fin 4) ℝ k) a b
  simp only [coordinateCoefficient, ContinuousLinearMap.neg_apply, inner_neg_left,
    inner_neg_right]
  linarith

/- Every solution of the actual frame equation has zero derivative of each
fibre Gram entry, using original connection skewness rather than flatness. -/
theorem coordinateTransport_inner_hasDerivAt (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4)
    (F : ℝ → ActualModelEnd) (t : ℝ)
    (hzt : (z,t) ∈ coordinateParameterDomain S p k)
    (hF : HasDerivAt F ((coordinateCoefficient S hS p k (z,t)).comp (F t)) t)
    (a b : AdjointModel) :
    HasDerivAt (fun s => inner ℝ (F s a) (F s b)) 0 t := by
  have ha := hF.clm_apply (hasDerivAt_const t a)
  have hb := hF.clm_apply (hasDerivAt_const t b)
  have hi := ha.inner ℝ hb
  have hs := coordinateCoefficient_skew S hS p k (z,t) hzt (F t a) (F t b)
  simp only [ContinuousLinearMap.map_zero, add_zero, ContinuousLinearMap.comp_apply] at hi
  convert hi using 1
  linarith

/- The actual Gram matrix is preserved on the whole compact coordinate
interval. This proves a metric transport law, not flat all-direction parallelism. -/
theorem coordinateTransport_inner_preserved (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) {l u t₀ : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (ht₀ : t₀ ∈ Ioo l u) (F : ℝ → ActualModelEnd)
    (hFc : ContinuousOn F (Icc l u))
    (hF : ∀ t ∈ Ioo l u, HasDerivAt F
      ((coordinateCoefficient S hS p k (z,t)).comp (F t)) t)
    (a b : AdjointModel) :
    ∀ t ∈ Icc l u, inner ℝ (F t a) (F t b) = inner ℝ (F t₀ a) (F t₀ b) := by
  have hc : ContinuousOn (fun t => inner ℝ (F t a) (F t b)) (Icc l u) :=
    (hFc.clm_apply continuousOn_const).inner (hFc.clm_apply continuousOn_const)
  have hd : ∀ t ∈ Ioo l u, HasDerivAt (fun s => inner ℝ (F s a) (F s b)) 0 t := by
    intro t ht
    exact coordinateTransport_inner_hasDerivAt S hS p k z F t
      (hseg t (Ioo_subset_Icc_self ht)) (hF t ht) a b
  exact ODE_solution_unique_of_mem_Icc
    (v := fun (_ : ℝ) (_ : ℝ) => (0 : ℝ)) (s := fun _ => Set.univ) (K := 0)
    (by intro t ht x hx y hy; simp)
    ht₀ hc hd (by simp) continuousOn_const
    (by intro t ht; exact hasDerivAt_const t _) (by simp) rfl

/- Invertible initial data cannot lose rank along the actual transport.
This uses the constructed original metric conservation and needs no flatness. -/
theorem coordinateTransport_injective (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) {l u t₀ : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (ht₀ : t₀ ∈ Ioo l u) (F : ℝ → ActualModelEnd)
    (hFc : ContinuousOn F (Icc l u))
    (hF : ∀ t ∈ Ioo l u, HasDerivAt F
      ((coordinateCoefficient S hS p k (z,t)).comp (F t)) t)
    (hinitial : Function.Injective (F t₀)) (t : ℝ) (ht : t ∈ Icc l u) :
    Function.Injective (F t) := by
  intro a b hab
  have hz : F t (a - b) = 0 := by simp only [map_sub, hab, sub_self]
  have hi := coordinateTransport_inner_preserved S hS p k z hseg ht₀ F hFc hF
    (a - b) (a - b) t ht
  have hz₀ : F t₀ (a - b) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [← hi, hz]
    simp only [inner_zero_left]
  have hab₀ : a - b = 0 := hinitial (by simpa only [map_zero] using hz₀)
  exact sub_eq_zero.mp hab₀

/- A coordinate solution with injective initial frame determines a genuine
continuous-linear frame equivalence at each point. This is constructed from
original metric conservation and finite dimension, not supplied as an inverse. -/
def coordinateTransportEquiv (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) {l u t₀ : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (ht₀ : t₀ ∈ Ioo l u) (F : ℝ → ActualModelEnd)
    (hFc : ContinuousOn F (Icc l u))
    (hF : ∀ t ∈ Ioo l u, HasDerivAt F
      ((coordinateCoefficient S hS p k (z,t)).comp (F t)) t)
    (hinitial : Function.Injective (F t₀)) (t : ℝ) (ht : t ∈ Icc l u) :
    AdjointModel ≃L[ℝ] AdjointModel :=
  let hinj := coordinateTransport_injective S hS p k z hseg ht₀ F hFc hF hinitial t ht
  (LinearEquiv.ofBijective (F t).toLinearMap
    ⟨hinj, (LinearMap.injective_iff_surjective (f := (F t).toLinearMap)).mp hinj⟩).toContinuousLinearEquiv

@[simp] theorem coordinateTransportEquiv_apply (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) {l u t₀ : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (ht₀ : t₀ ∈ Ioo l u) (F : ℝ → ActualModelEnd)
    (hFc : ContinuousOn F (Icc l u))
    (hF : ∀ t ∈ Ioo l u, HasDerivAt F
      ((coordinateCoefficient S hS p k (z,t)).comp (F t)) t)
    (hinitial : Function.Injective (F t₀)) (t : ℝ) (ht : t ∈ Icc l u) (a : AdjointModel) :
    coordinateTransportEquiv S hS p k z hseg ht₀ F hFc hF hinitial t ht a = F t a := rfl

/- Both inverse identities concern the same actual solution and original
rank-three fibre. Time-reversal ODE and external parameter smoothness are
separate remaining obligations, not inferred from this pointwise inverse. -/
theorem coordinateTransport_inverse_identities (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) {l u t₀ : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (ht₀ : t₀ ∈ Ioo l u) (F : ℝ → ActualModelEnd)
    (hFc : ContinuousOn F (Icc l u))
    (hF : ∀ t ∈ Ioo l u, HasDerivAt F
      ((coordinateCoefficient S hS p k (z,t)).comp (F t)) t)
    (hinitial : Function.Injective (F t₀)) (t : ℝ) (ht : t ∈ Icc l u) (a : AdjointModel) :
    let E := coordinateTransportEquiv S hS p k z hseg ht₀ F hFc hF hinitial t ht
    E.symm (F t a) = a ∧ F t (E.symm a) = a := by
  let E := coordinateTransportEquiv S hS p k z hseg ht₀ F hFc hF hinitial t ht
  exact ⟨E.symm_apply_apply a, E.apply_symm_apply a⟩

/- Construct an actual solution from any initial genuine frame; every point
of the admissible compact segment has an invertible frame. No solution or
inverse is an input to this existence theorem. -/
theorem coordinateTransport_exists_invertible (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4)
    {l u : ℝ} (t₀ : Icc l u) (ht₀ : (t₀ : ℝ) ∈ Ioo l u)
    (F₀ : AdjointModel ≃L[ℝ] AdjointModel) (a K : NNReal)
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (hK : ∀ t ∈ Icc l u, ‖coordinateOperator S hS p k (z,t)‖ ≤ (K : ℝ))
    (hsize : (K : ℝ) * (‖F₀.toContinuousLinearMap‖ + a) *
      max (u - t₀) ((t₀ : ℝ) - l) ≤ a) :
    ∃ F : ℝ → ActualModelEnd, F t₀ = F₀.toContinuousLinearMap ∧
      (∀ t ∈ Icc l u, HasDerivWithinAt F
        ((coordinateCoefficient S hS p k (z,t)).comp (F t)) (Icc l u) t) ∧
      ∀ t ∈ Icc l u, Function.Bijective (F t) := by
  obtain ⟨F, hzero, hF⟩ := coordinateTransport_exists S hS p k z t₀
    F₀.toContinuousLinearMap a K hseg hK hsize
  have hc : ContinuousOn F (Icc l u) := fun t ht => (hF t ht).continuousWithinAt
  have hd : ∀ t ∈ Ioo l u, HasDerivAt F
      ((coordinateCoefficient S hS p k (z,t)).comp (F t)) t := by
    intro t ht
    exact (hF t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hi : Function.Injective (F t₀) := by rw [hzero]; exact F₀.injective
  refine ⟨F, hzero, hF, ?_⟩
  intro t ht
  have hinj := coordinateTransport_injective S hS p k z hseg ht₀ F hc hd hi t ht
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (F t).toLinearMap)).mp hinj⟩

/- Nondegenerate local transport is actually produced from a coordinate box
and an initial invertible frame. The compact coefficient bound and Picard
small-time inequality are both discharged here, not added as hypotheses. -/
theorem coordinateTransport_local_exists (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4)
    (R : ℝ) (hR : 0 < R)
    (hbox : ∀ t ∈ Icc (-R) R, (z,t) ∈ coordinateParameterDomain S p k)
    (F₀ : AdjointModel ≃L[ℝ] AdjointModel) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∃ F : ℝ → ActualModelEnd,
      F 0 = F₀.toContinuousLinearMap ∧
      (∀ t ∈ Icc (-δ) δ, HasDerivWithinAt F
        ((coordinateCoefficient S hS p k (z,t)).comp (F t)) (Icc (-δ) δ) t) ∧
      ∀ t ∈ Icc (-δ) δ, Function.Bijective (F t) := by
  obtain ⟨K, hK⟩ := coordinateOperator_bounded S hS p k z hbox
  let L : ℝ := (K : ℝ) * (‖F₀.toContinuousLinearMap‖ + 1)
  have hL : 0 ≤ L := mul_nonneg K.2 (by positivity)
  let δ : ℝ := min R (1 / (L + 1))
  have hδ : 0 < δ := lt_min hR (one_div_pos.mpr (by linarith))
  have hδR : δ ≤ R := min_le_left _ _
  have hδL : δ ≤ 1 / (L + 1) := min_le_right _ _
  have hs : L * δ ≤ 1 := by
    calc
      L * δ ≤ L * (1 / (L + 1)) := mul_le_mul_of_nonneg_left hδL hL
      _ = L / (L + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hsub : Icc (-δ) δ ⊆ Icc (-R) R := by
    intro t ht
    exact ⟨(neg_le_neg hδR).trans ht.1, ht.2.trans hδR⟩
  refine ⟨δ, hδ, hδR, ?_⟩
  exact coordinateTransport_exists_invertible S hS p k z
    ⟨0, by constructor <;> linarith⟩ (by constructor <;> linarith) F₀ 1 K
    (fun t ht => hbox t (hsub ht)) (fun t ht => hK t (hsub ht))
    (by simpa [L] using hs)

/- Each actual coordinate solution is C-infinity in its time variable.
This does not assert smooth dependence on the remaining coordinates or on
initial data; those separate parameter obligations remain open. -/
theorem coordinateTransport_time_smooth (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4) {l u : ℝ}
    (hseg : ∀ t ∈ Icc l u, (z,t) ∈ coordinateParameterDomain S p k)
    (F : ℝ → ActualModelEnd)
    (hF : ∀ t ∈ Icc l u, HasDerivWithinAt F
      ((coordinateCoefficient S hS p k (z,t)).comp (F t)) (Icc l u) t) :
    ContDiffOn ℝ ∞ F (Icc l u) := by
  have hA : ContDiffOn ℝ ∞ (fun t => coordinateOperator S hS p k (z,t)) (Icc l u) :=
    (coordinateOperator_smooth S hS p k).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn hseg
  have hv : ContDiffOn ℝ ∞
      (fun tx : ℝ × ActualModelEnd => coordinateOperator S hS p k (z,tx.1) tx.2)
      (Icc l u ×ˢ (Set.univ : Set ActualModelEnd)) := by
    exact (hA.comp contDiff_fst.contDiffOn (fun tx htx => htx.1)).clm_apply
      contDiff_snd.contDiffOn
  exact ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤)
    (f := fun t F => coordinateOperator S hS p k (z,t) F)
    (u := Set.univ) (α := F) hv hF (by intro t ht; trivial)

/- Right-composition with the initial frame gives an explicit family on the
same rank-three endomorphism space. No parameter-dependent ODE selection is
being used for the initial frame variable. -/
def initialFrameFamily (U : ℝ → ActualModelEnd) (tQ : ℝ × ActualModelEnd) : ActualModelEnd :=
  (U tQ.1).comp tQ.2

set_option maxHeartbeats 200000 in
theorem initialFrameFamily_smooth (U : ℝ → ActualModelEnd) {l u : ℝ}
    (hU : ContDiffOn ℝ ∞ U (Icc l u)) :
    ContDiffOn ℝ ∞ (initialFrameFamily U) (Icc l u ×ˢ (Set.univ : Set ActualModelEnd)) := by
  have h : ContDiffOn ℝ ∞ (fun tQ : ℝ × ActualModelEnd => U tQ.1)
      (Icc l u ×ˢ (Set.univ : Set ActualModelEnd)) :=
    hU.comp contDiff_fst.contDiffOn (fun tQ htQ => htQ.1)
  exact ((ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).contDiff.comp_contDiffOn h).clm_apply
    contDiff_snd.contDiffOn

/- The explicit initial-frame family obeys the original coordinate equation,
not merely a conjugate or re-tagged matrix equation. -/
set_option maxHeartbeats 200000 in
theorem initialFrameFamily_hasDerivWithinAt (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4)
    (U : ℝ → ActualModelEnd) {l u t : ℝ}
    (hU : HasDerivWithinAt U
      ((coordinateCoefficient S hS p k (z,t)).comp (U t)) (Icc l u) t)
    (Q : ActualModelEnd) :
    HasDerivWithinAt (fun s => initialFrameFamily U (s,Q))
      ((coordinateCoefficient S hS p k (z,t)).comp (initialFrameFamily U (t,Q)))
      (Icc l u) t := by
  let R : ActualModelEnd →L[ℝ] ActualModelEnd :=
    (ContinuousLinearMap.compL ℝ AdjointModel AdjointModel AdjointModel).flip Q
  have hd : HasDerivWithinAt (fun s => R (U s))
      (R ((coordinateCoefficient S hS p k (z,t)).comp (U t))) (Icc l u) t :=
    R.hasFDerivAt.comp_hasDerivWithinAt t hU
  convert hd using 1 <;> ext a <;> rfl

/- Actual local fundamental transport yields a jointly smooth time/initial-
frame family on ALL initial endomorphisms, with an invertible fundamental
transport at every time. Dependence on the external base coordinate z is not asserted. -/
set_option maxHeartbeats 200000 in
theorem actualInitialFrameFamily_exists (hS : S.GeometryConditions)
    (p : Completion.Surface d) (k : Fin 4) (z : Model 4)
    (R : ℝ) (hR : 0 < R)
    (hbox : ∀ t ∈ Icc (-R) R, (z,t) ∈ coordinateParameterDomain S p k) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ R ∧ ∃ U : ℝ → ActualModelEnd,
      U 0 = ContinuousLinearMap.id ℝ AdjointModel ∧
      ContDiffOn ℝ ∞ (initialFrameFamily U) (Icc (-δ) δ ×ˢ Set.univ) ∧
      (∀ Q : ActualModelEnd, ∀ t ∈ Icc (-δ) δ,
        HasDerivWithinAt (fun s => initialFrameFamily U (s,Q))
          ((coordinateCoefficient S hS p k (z,t)).comp (initialFrameFamily U (t,Q)))
          (Icc (-δ) δ) t) ∧
      ∀ t ∈ Icc (-δ) δ, Function.Bijective (U t) := by
  obtain ⟨δ, hδ, hδR, U, hzero, hU, hbij⟩ :=
    coordinateTransport_local_exists S hS p k z R hR hbox (ContinuousLinearEquiv.refl ℝ AdjointModel)
  have hsub : Icc (-δ) δ ⊆ Icc (-R) R := by
    intro t ht
    exact ⟨(neg_le_neg hδR).trans ht.1, ht.2.trans hδR⟩
  have hsmooth := coordinateTransport_time_smooth S hS p k z
    (fun t ht => hbox t (hsub ht)) U hU
  refine ⟨δ, hδ, hδR, U, hzero, initialFrameFamily_smooth U hsmooth, ?_, hbij⟩
  intro Q t ht
  exact initialFrameFamily_hasDerivWithinAt S hS p k z U (hU t ht) Q

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateCoefficient_skew
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateTransport_inner_hasDerivAt
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateTransport_inner_preserved

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateTransport_injective

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateTransport_inverse_identities

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateTransport_local_exists

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.coordinateTransport_time_smooth

#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG14.actualInitialFrameFamily_exists
