import DR02ActualRelativeHorizontal

universe uRaw36

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualOrdinaryWeighted
open SC01 DR01 GC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open DR02OriginalRelativeZeroActualConsumer DR02RelativeWeightedOpenExtension
open DR02RelativeWeightRestriction DR02RelativeWeightDefect
set_option linter.style.haveILetI false
attribute [local instance] Classical.propDecidable

section LocalAlgorithm0
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N]
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable {f : N → M} {S : Set N} (hS : IsOpen S) (hf : ContMDiffOn J I ∞ f S) (p : N) (q : M)
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
local notation "e" => extChartAt J p
local notation "b" => extChartAt I q


private def locDomain (f : N → M) (S : Set N) (p : N) (q : M) :=
  overlapDomain J p (S ∩ f ⁻¹' (extChartAt I q).source)
local notation "Ldom" => locDomain I J f S p q
include hS hf in
private theorem loc_preimage : IsOpen (S ∩ f ⁻¹' (extChartAt I q).source) :=
  hf.continuousOn.isOpen_inter_preimage hS (isOpen_extChartAt_source q)
private theorem loc_maps : MapsTo (coordMap I J f p q) Ldom (b).target :=
  fun _ hz => (b).map_source hz.2.2
include hf in
private theorem loc_contDiffOn :
    ContDiffOn ℝ ∞ (coordMap I J f p q) (locDomain I J f S p q) := by
  let U := locDomain I J f S p q
  have hs : ContMDiffOn 𝓘(ℝ,E') J ∞ (e).symm U :=
    (contMDiffOn_extChartAt_symm p).mono (fun _ hz => hz.1)
  have hfs : ContMDiffOn 𝓘(ℝ,E') I ∞ (f ∘ (e).symm) U := hf.comp hs (fun _ hz => hz.2.1)
  have hb : ContMDiffOn I 𝓘(ℝ,E) ∞ b (b).source := by
    have hsrc : (b).source = (chartAt H q).source := by simp [extChartAt]
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := I) (x := q) (n := ∞)
  exact (hb.comp hfs (fun _ hz => hz.2.2)).contDiffOn

include hS hf in
private theorem loc_fderiv {z : E'} (hz : z ∈ locDomain I J f S p q) :
    fderivWithin ℝ (coordMap I J f p q) (locDomain I J f S p q) z =
      (mfderiv I 𝓘(ℝ,E) b (f ((e).symm z))).comp
        ((mfderiv J I f ((e).symm z)).comp
          (mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z)) := by
  let U := locDomain I J f S p q
  have hd : UniqueDiffWithinAt ℝ U z :=
    overlapDomain_unique J p (loc_preimage I J hS hf q) z hz
  have hds : UniqueMDiffWithinAt 𝓘(ℝ,E') U z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hd
  have hm : MDifferentiableWithinAt 𝓘(ℝ,E') J (e).symm (range J) z :=
    mdifferentiableWithinAt_extChartAt_symm hz.1
  have h₁ : HasMFDerivWithinAt 𝓘(ℝ,E') J (e).symm U z
      (mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z) :=
    hm.hasMFDerivWithinAt.mono (fun _ hu => extChartAt_target_subset_range p hu.1)
  have h₂ := ((hf _ hz.2.1).contMDiffAt (hS.mem_nhds hz.2.1)).mdifferentiableAt (by simp)
  have hb : ContMDiffOn I 𝓘(ℝ,E) ∞ b (b).source := by
    have hsrc : (b).source = (chartAt H q).source := by simp [extChartAt]
    rw [hsrc]
    exact contMDiffOn_extChartAt (I := I) (x := q) (n := ∞)
  have h₃ := (hb.contMDiffAt ((isOpen_extChartAt_source q).mem_nhds hz.2.2)).mdifferentiableAt (by simp)
  have h := h₃.hasMFDerivAt.comp_hasMFDerivWithinAt z
    (h₂.hasMFDerivAt.comp_hasMFDerivWithinAt z h₁)
  have H := h.mfderivWithin hds
  rw [mfderivWithin_eq_fderivWithin] at H
  exact H

include hf hS in
private theorem loc_rawCoordinate (k : ℕ) (a : PointForms (M := M) I k)
    {z : E'} (hz : z ∈ locDomain I J f S p q) :
    nativeCoordinate J k (rawPullback I J f k a) p z =
      (nativeCoordinate I k a q (coordMap I J f p q z)).compContinuousLinearMap
      (fderivWithin ℝ (coordMap I J f p q) (locDomain I J f S p q) z) := by
  let y := (e).symm z
  let w := b (f y)
  have hw : w ∈ (b).target := (b).map_source hz.2.2
  have hwy : (b).symm w = f y := (b).left_inv hz.2.2
  have hdf := loc_fderiv I J hS hf p q hz
  have hId' := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := I) (x := q) hw
  change mfderivWithin 𝓘(ℝ,E) I (b).symm (range I) w ∘SL mfderiv I 𝓘(ℝ,E) b ((b).symm w) =
    ContinuousLinearMap.id ℝ (TangentSpace I ((b).symm w)) at hId'
  rw [hwy] at hId'
  let P := mfderivWithin 𝓘(ℝ,E') J (e).symm (range J) z
  let Q := mfderiv J I f y
  let A := mfderiv I 𝓘(ℝ,E) b (f y)
  let B := mfderivWithin 𝓘(ℝ,E) I (b).symm (range I) w
  ext v
  change ((a (f y)).compContinuousLinearMap Q).compContinuousLinearMap
      (P ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) v =
    ((a ((b).symm w)).compContinuousLinearMap
      (B ∘SL (NormedSpace.fromTangentSpace (𝕜 := ℝ) w).symm.toContinuousLinearMap)).compContinuousLinearMap
        (fderivWithin ℝ (coordMap I J f p q) (locDomain I J f S p q) z) v
  rw [hwy, hdf]
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg (a (f y))
  funext i
  -- TangentSpace is the original real model fiber; both coordinate
  -- identifications here are the canonical identity of the model space.
  change Q (P (v i)) = B (A (Q (P (v i))))
  exact (congrArg (fun L : TangentSpace I (f y) →L[ℝ] TangentSpace I (f y) =>
    L (Q (P (v i)))) hId').symm


include hf hS in
private theorem loc_raw_smooth [FiniteDimensional ℝ E'] (k : ℕ) (a : NativeSmooth (M:=M) I k) :
    ContDiffOn ℝ ∞ (nativeCoordinate J k (rawPullback I J f k a.val) p) Ldom := by
  have hC := loc_contDiffOn I J hf p q
  have hu := overlapDomain_unique J p (loc_preimage I J hS hf q)
  exact (contDiffOn_alternatingPullback
    ((a.property q).comp hC (loc_maps I J (f:=f) (S:=S) p q)) (hC.fderivWithin hu (by simp))).congr
    (fun _ hz => loc_rawCoordinate I J hS hf p q k a.val hz)
end LocalAlgorithm0

section LocalAlgorithm1
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
variable (S : TopologicalSpace.Opens N) (f : N → M) (hf : ContMDiffOn J I ∞ f S)
variable (w : N → ℝ) (hw : ContMDiff J 𝓘(ℝ,ℝ) ∞ w)
variable (hzero : ∀ y ∉ S, ∀ᶠ v in 𝓝 y, w v = 0)
private def weightedRaw (k : ℕ) (a : PointForms (M:=M) I k) : PointForms (M:=N) J k :=
  fun y => w y • (rawPullback I J f k a y)
private theorem weighted_coordinate (k : ℕ) (a : PointForms (M:=M) I k) (p : N) (z : E') :
    nativeCoordinate J k (weightedRaw I J f w k a) p z =
      w ((extChartAt J p).symm z) • nativeCoordinate J k (rawPullback I J f k a) p z := rfl
include hw hf hzero in
private theorem weightedNative_smooth (k : ℕ) (a : NativeSmooth (M:=M) I k) :
    weightedRaw I J f w k a.val ∈ NativeSmooth (M:=N) J k := by
  intro p z hz
  let e := extChartAt J p
  let y := e.symm z
  have hfun : nativeCoordinate J k (weightedRaw I J f w k a.val) p =
    fun u => w (e.symm u) • nativeCoordinate J k (rawPullback I J f k a.val) p u :=
      funext (weighted_coordinate I J f w k a.val p)
  rw [hfun]
  by_cases hy : y ∈ S
  · let q := f y
    have hdom : z ∈ locDomain I J f (S : Set N) p q := ⟨hz,hy,mem_extChartAt_source _⟩
    have hN : locDomain I J f (S : Set N) p q ∈ nhdsWithin z e.target :=
      (nhdsWithin_mono _ (extChartAt_target_subset_range p))
        (overlapDomain_mem_nhdsWithin J p (loc_preimage I J S.isOpen hf q) hdom)
    have hr := ((loc_raw_smooth I J S.isOpen hf p q k a) z hdom).mono_of_mem_nhdsWithin hN
    have hs : ContDiffOn ℝ ∞ (fun u => w (e.symm u)) e.target :=
      (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I:=J) (n:=∞) p)).contDiffOn
    exact (hs z hz).smul hr
  · have h := ((contMDiffOn_extChartAt_symm (I:=J) (n:=∞) p).continuousOn z hz).eventually (hzero y hy)
    have he : (fun u => w (e.symm u) • nativeCoordinate J k (rawPullback I J f k a.val) p u)
      =ᶠ[nhdsWithin z e.target] fun _ => 0 := by
      filter_upwards [h] with u hu; rw [hu]; ext v
      exact zero_smul ℝ (nativeCoordinate J k (rawPullback I J f k a.val) p u v)
    exact contDiffWithinAt_const.congr_of_eventuallyEq he (by
      change w y • _ = _; rw [((hzero y hy).self_of_nhds : w y = 0)]; ext v
      exact zero_smul ℝ (nativeCoordinate J k (rawPullback I J f k a.val) p z v))
private def weightedNative (k : ℕ) : NativeSmooth (M:=M) I k →ₗ[ℂ] NativeSmooth (M:=N) J k where
  toFun a := ⟨_,weightedNative_smooth I J S f hf w hw hzero k a⟩
  map_add' a b := by
    apply Subtype.ext; funext p; ext v
    exact smul_add (w p) ((rawPullback I J f k a.val p) v) ((rawPullback I J f k b.val p) v)
  map_smul' c a := by
    apply Subtype.ext; funext p; ext v
    exact smul_comm (w p) c ((rawPullback I J f k a.val p) v)
end LocalAlgorithm1

section LocalAlgorithm2
variable {E H M E' H' N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E']
variable (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
variable [IsManifold I ∞ M] [IsManifold J ∞ N]
variable (S : TopologicalSpace.Opens N) (f : N → M) (hf : ContMDiffOn J I ∞ f S)
variable (w : N → ℝ) (hw : ContMDiff J 𝓘(ℝ,ℝ) ∞ w)
variable (hzero : ∀ y ∉ S, ∀ᶠ v in 𝓝 y, w v = 0)
variable {E₀ H₀ P₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀]
  [TopologicalSpace P₀] [ChartedSpace H₀ P₀] [FiniteDimensional ℝ E₀]
variable (L : ModelWithCorners ℝ E₀ H₀) [IsManifold L ∞ P₀]
variable (i : P₀ → N) (hi : ContMDiff L J ∞ i) (hin : ∀ b, i b ∈ S)
variable (g : P₀ → M) (hg : ContMDiff L I ∞ g)
variable (hret : ∀ b, f (i b) = g b)
include hin hret in
private theorem weightedNative_exact_pullback (k : ℕ) (a : NativeSmooth (M:=M) I k) (b : P₀) :
    (nativeSmoothPullback J L hi k (weightedNative I J S f hf w hw hzero k a)).val b =
      w (i b) • (nativeSmoothPullback I L hg k a).val b := by
  have hd := ((hf (i b) (hin b)).contMDiffAt (S.isOpen.mem_nhds (hin b))).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp b hd ((hi b).mdifferentiableAt (by simp))
  have heq : f ∘ i = g := funext hret
  have h : rawPullback J L i k (weightedRaw I J f w k a.val) b =
      w (i b) • rawPullback I L (f ∘ i) k a.val b := by
    ext v
    change w (i b) • a.val (f (i b)) (fun j => mfderiv J I f (i b) (mfderiv L J i b (v j))) =
      w (i b) • a.val (f (i b)) (fun j => mfderiv L I (f ∘ i) b (v j))
    rw [hcomp]; rfl
  rw [heq] at h
  exact h
end LocalAlgorithm2

private def inc {M : Type*} [TopologicalSpace M]
    {U V : TopologicalSpace.Opens M} (h : U ≤ V) : U → V :=
  fun z => ⟨z.val,h z.property⟩

private def overlapOpen {M : Type*} [TopologicalSpace M]
    (U V : TopologicalSpace.Opens M) : TopologicalSpace.Opens V :=
  ⟨Subtype.val ⁻¹' (U : Set M), U.isOpen.preimage continuous_subtype_val⟩

section OrdinaryOpens
set_option backward.isDefEq.respectTransparency true
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
  {U V : TopologicalSpace.Opens M}

private theorem inc_smooth (h : U ≤ V) : ContMDiff I I ∞ (inc h) :=
  (ContMDiff.subtypeVal_comp_iff V (inc h)).mp contMDiff_subtype_val

private theorem ret_smooth (b : U) :
    ContMDiffOn I I ∞ (openLift U (Subtype.val : V → M) b) (overlapOpen U V) :=
  openLift_contMDiffOn I I U (Subtype.val : V → M) b (overlapOpen U V : Set V)
    (fun _ hz => hz) contMDiff_subtype_val.contMDiffOn

private theorem inc_ret (h : U ≤ V) (b : U) (z : V) (hz : z ∈ overlapOpen U V) :
    inc h (openLift U Subtype.val b z) = z := by
  apply Subtype.ext
  exact openLift_val U Subtype.val b z hz

private theorem ret_inc (h : U ≤ V) (b z : U) :
    openLift U Subtype.val b (inc h z) = z := by
  apply Subtype.ext
  exact openLift_val U Subtype.val b (inc h z) z.property

private theorem inc_deriv_right (h : U ≤ V) (b : U) (z : V) (hz : z ∈ overlapOpen U V) :
    mfderiv I I (inc h) (openLift U Subtype.val b z) ∘SL
      mfderiv I I (openLift U (Subtype.val : V → M) b) z =
      ContinuousLinearMap.id ℝ (TangentSpace I z) := by
  have he : inc h ∘ openLift U (Subtype.val : V → M) b =ᶠ[𝓝 z] id := by
    filter_upwards [(overlapOpen U V).isOpen.mem_nhds hz] with y hy
    exact inc_ret h b y hy
  have hs := (ret_smooth I b).contMDiffAt ((overlapOpen U V).isOpen.mem_nhds hz)
  rw [← mfderiv_comp z ((inc_smooth I h).mdifferentiableAt (by simp))
    (hs.mdifferentiableAt (by simp)), he.mfderiv_eq, mfderiv_id]
  rfl
end OrdinaryOpens

section OrdinaryAlgorithm
variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
 (I : ModelWithCorners ℝ E H) [IsManifold I ∞ X]
 {U V : TopologicalSpace.Opens X} (h : U ≤ V)
private abbrev openForms (U : TopologicalSpace.Opens X) (q : ℕ) := NativeSmooth (M := U) I q
variable (ρ : V → ℝ) (hρ : ContMDiff I 𝓘(ℝ,ℝ) ∞ ρ)
variable (hs : tsupport ρ ⊆ (overlapOpen U V : Set V))
include hs in
private theorem eventually_zero {z : V} (hz : z ∉ overlapOpen U V) :
    ∀ᶠ y in 𝓝 z, ρ y = 0 := by
  have hzρ : z ∉ tsupport ρ := fun ht => hz (hs ht)
  have hN : (tsupport ρ)ᶜ ∈ 𝓝 z := isClosed_closure.isOpen_compl.mem_nhds hzρ
  filter_upwards [hN] with y hy
  by_contra hy'
  exact hy (subset_closure hy')

private def ordinaryT (q : ℕ) : openForms I U q →ₗ[ℂ] openForms I V q := by
  classical
  exact if hU : Nonempty U then
    weightedNative I I (overlapOpen U V) (openLift U Subtype.val (Classical.choice hU))
      (ret_smooth I _) ρ hρ (fun _ hz => eventually_zero ρ hs hz) q
  else 0

private theorem ordinaryT_outside (q : ℕ) (a : openForms I U q)
    (z : V) (hz : z ∉ tsupport ρ) :
    (ordinaryT I ρ hρ hs q a).val z = 0 := by
  have hz0 : ρ z = 0 := by
    by_contra hne
    exact hz (subset_closure hne)
  classical
  by_cases hU : Nonempty U
  · simp only [ordinaryT, hU, dite_true]
    change ρ z • _ = 0
    rw [hz0]
    ext v
    exact zero_smul ℝ _
  · simp [ordinaryT, hU]

private theorem ordinaryT_on_U (q : ℕ) (a : openForms I U q) (z : U) :
    (nativeSmoothPullback I I (inc_smooth I h) q
      (ordinaryT I ρ hρ hs q a)).val z = ρ (inc h z) • a.val z := by
  classical
  have hU : Nonempty U := ⟨z⟩
  rw [ordinaryT, dite_eq_left hU]
  have hh := weightedNative_exact_pullback I I (overlapOpen U V)
    (openLift U Subtype.val (Classical.choice hU)) (ret_smooth I _) ρ hρ
    (fun _ hz => eventually_zero ρ hs hz) I
    (inc h) (inc_smooth I h) (fun y => y.property)
    (id : U → U) contMDiff_id (ret_inc h _) q a z
  rw [show (nativeSmoothPullback I I contMDiff_id q a).val z = a.val z by
    change (a.val z).compContinuousLinearMap (mfderiv I I id z) = _
    rw [mfderiv_id]; ext v; rfl] at hh
  exact hh

end OrdinaryAlgorithm

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => SC01.Filled x d n
local notation "IF" => 𝓡∂ 4
section ActualCell
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "P" => (rawSelected x d n hn raw)
attribute [local irreducible] rawSelected
local notation "rawJ" => inclusion (actualBoundary x d n hn) true
local notation "j" => inclusion (actualBoundary x d n hn) true

private theorem ins_le (i : (P).partition.labels) (s : Finset (P).partition.labels) :
    W x d n hn raw (insert i s) ≤ W x d n hn raw s := by
  classical
  change ((↑(W x d n hn raw (insert i s)) : Set F) ⊆ (↑(W x d n hn raw s) : Set F))
  intro z hz
  exact mem_iInter₂.mpr fun a ha => mem_iInter₂.mp hz a (Finset.mem_insert_of_mem ha)

private def wi (i : (P).partition.labels) (s : Finset (P).partition.labels)
    (z : W x d n hn raw s) : ℝ := (P).partition.weight i.val (j z.val)

private theorem wi_smooth (i : (P).partition.labels) (s : Finset (P).partition.labels) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF 𝓘(ℝ,ℝ) ∞ (wi x d n hn raw i s) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := (actualGC01Data x d n hn).atlas
  letI := (actualDoubleAtlasClasses (actualGC01Data x d n hn)).1
  exact ((P).partition.smooth i).comp
    ((actualFirstCopy_contMDiff x d n hn (actualGC01Data x d n hn)).comp contMDiff_subtype_val)

private theorem wi_support (i : (P).partition.labels) (s : Finset (P).partition.labels) :
    tsupport (wi x d n hn raw i s) ⊆ (overlapOpen (W x d n hn raw (insert i s)) (W x d n hn raw s) : Set _) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := actualBoundaryChartedSpace x d n hn
  letI := actualBoundary_smoothAtlas x d n hn
  letI := (actualGC01Data x d n hn).atlas
  letI := (actualDoubleAtlasClasses (actualGC01Data x d n hn)).1
  classical
  let f := fun z : W x d n hn raw s => j z.val
  have hf : Continuous f :=
    (actualFirstCopy_contMDiff x d n hn (actualGC01Data x d n hn)).continuous.comp continuous_subtype_val
  have hpre : tsupport (wi x d n hn raw i s) ⊆ f ⁻¹' tsupport ((P).partition.weight i.val) :=
    closure_minimal (fun _ hz => subset_closure hz) (isClosed_closure.preimage hf)
  intro z hz
  have hi := (P).partition.subordinate i (hpre hz)
  exact mem_iInter₂.mpr (fun a ha => by
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · exact hi
    · exact mem_iInter₂.mp z.property _ ha')

private theorem inc_deriv {U V : TopologicalSpace.Opens F} (uv : U ≤ V) (p : U) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    mfderiv IF IF (inc uv) p =
      ContinuousLinearMap.id ℝ E4 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let f : U → V := fun z => ⟨z.val,uv z.property⟩
  have hf : ContMDiff IF IF ∞ f :=
    (ContMDiff.subtypeVal_comp_iff V f).mp contMDiff_subtype_val
  have hv : ContMDiff IF IF ∞ (Subtype.val : V → F) := contMDiff_subtype_val
  have fd := mfderiv_comp p (hv.mdifferentiable (by simp) (f p)) (hf.mdifferentiable (by simp) p)
  change mfderiv IF IF (Subtype.val : U → F) p =
    (mfderiv IF IF (Subtype.val : V → F) (f p)).comp (mfderiv IF IF f p) at fd
  rw [GC01.openSubtype_mfderiv_identity,GC01.openSubtype_mfderiv_identity] at fd
  exact fd.symm

def ordinaryOneCell (i : (P).partition.labels) (s : Finset (P).partition.labels) (q : ℕ) :
    localForms x d n hn (W x d n hn raw (insert i s)) q →ₗ[ℂ]
      localForms x d n hn (W x d n hn raw s) q := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact ordinaryT IF (wi x d n hn raw i s) (wi_smooth x d n hn raw i s)
    (wi_support x d n hn raw i s) q

theorem ordinaryOneCell_inside (i : (P).partition.labels) (s : Finset (P).partition.labels) (q : ℕ)
    (a : localForms x d n hn (W x d n hn raw (insert i s)) q)
    (p : W x d n hn raw (insert i s)) :
    letI := capFilledChartedSpace x d n hn
    (ordinaryOneCell x d n hn raw i s q a).val (inc (ins_le x d n hn raw i s) p) =
      (P).partition.weight i.val (j p.val) • a.val p := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let h := ins_le x d n hn raw i s
  have ht := ordinaryT_on_U IF h (wi x d n hn raw i s) (wi_smooth x d n hn raw i s)
    (wi_support x d n hn raw i s) q a p
  change ((ordinaryOneCell x d n hn raw i s q a).val (inc h p)).compContinuousLinearMap
    (mfderiv IF IF (inc h) p) = _ at ht
  rw [inc_deriv x d n hn h p] at ht
  exact ht

theorem ordinaryOneCell_outside (i : (P).partition.labels) (s : Finset (P).partition.labels) (q : ℕ)
    (a : localForms x d n hn (W x d n hn raw (insert i s)) q)
    (p : W x d n hn raw s)
    (hp : p ∉ tsupport (fun w : W x d n hn raw s => (P).partition.weight i.val (j w.val))) :
    (ordinaryOneCell x d n hn raw i s q a).val p = 0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact ordinaryT_outside IF _ _ _ q a p hp

set_option maxHeartbeats 550000 in
theorem ordinaryOneCell_agrees (i : (P).partition.labels) (s : Finset (P).partition.labels) (q : ℕ)
    (a : localRelative x d n hn (W x d n hn raw (insert i s)) q) :
    ordinaryOneCell x d n hn raw i s q a.val = (actualOneCell x d n hn raw i s q a).val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply Subtype.ext
  funext p
  let h := ins_le x d n hn raw i s
  by_cases hp : p.val ∈ W x d n hn raw (insert i s)
  · let p' : W x d n hn raw (insert i s) := ⟨p.val,hp⟩
    have ha := actualOneCell_inside x d n hn raw i s q a p'
    change ((actualOneCell x d n hn raw i s q a).val.val
      (inc h p')).compContinuousLinearMap (mfderiv IF IF (inc h) p') = _ at ha
    have hd := inc_deriv x d n hn h p'
    let b : E4 [⋀^Fin q]→L[ℝ] ℂ :=
      (actualOneCell x d n hn raw i s q a).val.val (inc h p')
    have he : b.compContinuousLinearMap (mfderiv IF IF (inc h) p') = b :=
      Eq.trans (congrArg b.compContinuousLinearMap hd) (by rfl)
    have hb := he.symm.trans ha
    exact (ordinaryOneCell_inside x d n hn raw i s q a.val p').trans hb.symm
  · have hs : p ∉ tsupport (wi x d n hn raw i s) :=
      fun hx => hp (wi_support x d n hn raw i s hx)
    exact (ordinaryOneCell_outside x d n hn raw i s q a.val p hs).trans
      (actualOneCell_outside x d n hn raw i s q a p hs).symm
end ActualCell

def ordinaryPull {U V : TopologicalSpace.Opens F} (uv : U ≤ V) (q : ℕ) :
    localForms x d n hn V q →ₗ[ℂ] localForms x d n hn U q := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact nativeSmoothPullback IF IF (inc_smooth IF uv) q

theorem ordinaryPull_agrees {U V : TopologicalSpace.Opens F} (uv : U ≤ V) (q : ℕ)
    (a : localRelative x d n hn V q) :
    ordinaryPull x d n hn uv q a.val = (relPull x d n hn uv q a).val := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  exact (relPull_val x d n hn uv q a).symm

theorem ordinaryPull_inside {U V : TopologicalSpace.Opens F} (uv : U ≤ V) (q : ℕ)
    (a : localForms x d n hn V q) (p : U) :
    letI := capFilledChartedSpace x d n hn
    (ordinaryPull x d n hn uv q a).val p = a.val (inc uv p) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  change (a.val (inc uv p)).compContinuousLinearMap (mfderiv IF IF (inc uv) p) = _
  rw [inc_deriv x d n hn uv p]
  rfl

#print axioms ordinaryOneCell_inside
#print axioms ordinaryOneCell_outside
#print axioms ordinaryOneCell_agrees
#print axioms ordinaryPull_agrees
#print axioms ordinaryPull_inside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02ActualOrdinaryWeighted
