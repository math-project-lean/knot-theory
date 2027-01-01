import DR02RelativeWeightRestriction

universe uRaw36

/- Source-only; no historical SC14 native import. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open Set Function Filter Manifold Topology
open scoped ContDiff Manifold Topology

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02RelativeWeightDefect
open SC01 DR01 GC01
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open DR02RelativeWeightedOpenExtension DR02RelativeWeightRestriction
open DR02OriginalRelativeZeroActualConsumer

section LocalAlgorithms
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]

-- Port the SC14 local calculation, not its native package or ordinary complex.
private theorem weightDerivative {k : ℕ} {U : Set E} {p : E}
    (hU : UniqueDiffWithinAt ℝ U p)
    (w : E → ℝ) (a : E → E [⋀^Fin k]→L[ℝ] ℂ)
    (hw : DifferentiableWithinAt ℝ w U p) (ha : DifferentiableWithinAt ℝ a U p) :
    extDerivWithin (fun z => w z • a z) U p =
      w p • extDerivWithin a U p +
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
        ((fderivWithin ℝ w U p).smulRight (a p)) := by
  have D := (hw.hasFDerivWithinAt.smul ha.hasFDerivWithinAt).fderivWithin hU
  change ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
      (fderivWithin ℝ (w • a) U p) =
    w p • ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
      (fderivWithin ℝ a U p) + _
  rw [D,map_add,map_smul]

private theorem dZeroGerm (k : ℕ) (a : NativeSmooth (M:=M) I k) (p : M)
    (ha : ∀ᶠ q in 𝓝 p, a.val q = 0) : (nativeD I k a).val p = 0 := by
  let e := extChartAt I p
  let z := e p
  let f := nativeCoordinate I k a.val p
  have hps : p ∈ e.source := mem_extChartAt_source p
  have hz : z ∈ e.target := e.map_source hps
  have hs : e.symm z = p := e.left_inv hps
  have hc : ContinuousWithinAt e.symm e.target z :=
    (continuousOn_extChartAt_symm (I := I) (x := p)) z hz
  have ha' : ∀ᶠ q in 𝓝 (e.symm z), a.val q = 0 := hs.symm ▸ ha
  have he : f =ᶠ[𝓝[e.target] z] (fun _ => 0) := by
    filter_upwards [hc.eventually ha'] with u hu
    let L : E →L[ℝ] E :=
      mfderivWithin 𝓘(ℝ,E) I e.symm (range I) u ∘SL
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) u).symm.toContinuousLinearMap
    exact (congrArg (fun A : E [⋀^Fin k]→L[ℝ] ℂ => A.compContinuousLinearMap L) hu).trans (by rfl)
  have h0 : f z = 0 := by
    have hh : a.val p = 0 := ha.self_of_nhds
    have hp := nativeCoordinate_at_center I k a.val p
    change f z = _ at hp
    refine hp.trans ?_
    exact (congrArg (fun A : E [⋀^Fin k]→L[ℝ] ℂ => A.compContinuousLinearMap
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm.toContinuousLinearMap) hh).trans (by rfl)
  apply nativeCoordinate_center_injective I (k+1) p
  change nativeCoordinate I (k+1) (nativeRawD I k a.val) p z =
    nativeCoordinate I (k+1) (0 : PointForms (M:=M) I (k+1)) p z
  rw [nativeCoordinate_nativeRawD I k a p z hz, nativeCoordinate_zero]
  have hh := he.fderivWithin_eq (𝕜 := ℝ) h0
  unfold extDerivWithin
  rw [hh,fderivWithin_const_apply]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp
private theorem defectZeroAt (q : ℕ) (b : NativeSmooth (M := M) I q)
    (c : NativeSmooth (M := M) I (q+1)) (y : M)
    (hb : ∀ᶠ z in 𝓝 y, b.val z = 0) (hc : c.val y = 0) :
    (nativeD I q b + (-1 : ℂ) • c).val y = 0 := by
  change (nativeD I q b).val y + (-1 : ℂ) • c.val y = 0
  rw [dZeroGerm I q b y hb, hc]
  apply ContinuousAlternatingMap.ext
  intro v
  simp

/-- Derivative of the actual restricted form, minus the separately restricted
weighted derivative. No multiplier is built here: use the two point readbacks. -/
private theorem derivative_minus_weighted
    (w : M → ℝ) (hw : ContMDiff I 𝓘(ℝ,ℝ) ∞ w) (q : ℕ)
    (a b : NativeSmooth (M := M) I q) (c : NativeSmooth (M := M) I (q+1))
    (hb : ∀ p, b.val p = w p • a.val p)
    (hc : ∀ p, c.val p = w p • (nativeD I q a).val p)
    (p : M) (z : E) (hz : z ∈ (extChartAt I p).target) :
    let e := extChartAt I p
    let f := w ∘ e.symm
    let form := nativeCoordinate I q a.val p
    nativeCoordinate I (q+1) (nativeD I q b + (-1 : ℂ) • c).val p z =
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℂ
        ((fderivWithin ℝ f e.target z).smulRight (form z)) := by
  intro e f form
  have hF : ContDiffOn ℝ ∞ f e.target :=
    (hw.comp_contMDiffOn (contMDiffOn_extChartAt_symm (I:=I) (n:=∞) p)).contDiffOn
  have hb' : nativeCoordinate I q b.val p = fun y => f y • form y := by
    funext y
    dsimp only [nativeCoordinate]
    rw [hb]
    rfl
  have hc' : nativeCoordinate I (q+1) c.val p z =
      f z • nativeCoordinate I (q+1) (nativeD I q a).val p z := by
    dsimp only [nativeCoordinate]
    rw [hc]
    rfl
  have hSub : nativeCoordinate I (q+1) (nativeD I q b + (-1 : ℂ) • c).val p z =
      nativeCoordinate I (q+1) (nativeD I q b).val p z + (-1 : ℂ) •
        nativeCoordinate I (q+1) c.val p z := by ext v; rfl
  rw [hSub,hc']
  change nativeCoordinate I (q+1) (nativeRawD I q b.val) p z + (-1 : ℂ) •
    (f z • nativeCoordinate I (q+1) (nativeRawD I q a.val) p z) = _
  rw [nativeCoordinate_nativeRawD I q b p z hz, nativeCoordinate_nativeRawD I q a p z hz, hb']
  rw [weightDerivative (uniqueDiffOn_extChartAt_target p z hz) f form
      (hF.differentiableOn (by simp) z hz) ((a.property p).differentiableOn (by simp) z hz)]
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, neg_one_mul]
  abel
end LocalAlgorithms

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "F" => SC01.Filled x d n
local notation "IF" => 𝓡∂ 4

private def cellInc {U V : TopologicalSpace.Opens F} (h : U ≤ V) : U → V :=
  fun z => ⟨z.val,h z.property⟩

private theorem cellInc_smooth {U V : TopologicalSpace.Opens F} (h : U ≤ V) :
    letI := capFilledChartedSpace x d n hn
    ContMDiff IF IF ∞ (cellInc x d n h) := by
  letI := capFilledChartedSpace x d n hn
  exact (ContMDiff.subtypeVal_comp_iff V (cellInc x d n h)).mp contMDiff_subtype_val

/-- Exact CP5 native pullback underlying the existing relative restriction. -/
theorem relPull_val {U V : TopologicalSpace.Opens F} (h : U ≤ V) (q : ℕ)
    (a : localRelative x d n hn V q) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    (relPull x d n hn h q a).val =
      nativeSmoothPullback IF IF (cellInc_smooth x d n hn h) q a.val := rfl

theorem relPull_localRelativeD {U V : TopologicalSpace.Opens F} (h : U ≤ V)
    (q : ℕ) (a : localRelative x d n hn V q) :
    relPull x d n hn h (q+1) (localRelativeD x d n hn V q a) =
      localRelativeD x d n hn U q (relPull x d n hn h q a) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  apply Subtype.ext
  rw [relPull_val,localRelativeD_underlying,localRelativeD_underlying,relPull_val]
  exact (congrArg (fun L => L a.val) (nativeD_pullback IF IF (cellInc_smooth x d n hn h) q)).symm

section Actual
attribute [local instance] Classical.propDecidable
variable (raw : KnotHolonomy.FullContracts20261013.ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "P" => (rawSelected x d n hn raw)
local notation "J" => inclusion (actualBoundary x d n hn) true
attribute [local irreducible] rawSelected

private theorem cellLe (i : (P).partition.labels) (s : Finset (P).partition.labels) :
    W x d n hn raw (insert i s) ≤ W x d n hn raw s :=
  actual_W_anti x d n hn raw (Finset.subset_insert i s)

private def mapDiff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Module ℂ M] [Module ℂ N]
    (U : Submodule ℂ M) (V : Submodule ℂ N)
    (a b : U →ₗ[ℂ] V) : U →ₗ[ℂ] V := a + (-1 : ℂ) • b

set_option maxHeartbeats 550000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The defect lies in the original relative kernel by construction. -/
def actualDefect (i : (P).partition.labels) (s : Finset (P).partition.labels) (q : ℕ) :
    localRelative x d n hn (W x d n hn raw (insert i s)) q →ₗ[ℂ]
      localRelative x d n hn (W x d n hn raw s) (q+1) :=
  mapDiff (localRelative x d n hn (W x d n hn raw (insert i s)) q)
    (localRelative x d n hn (W x d n hn raw s) (q+1))
    ((localRelativeD x d n hn (W x d n hn raw s) q).comp (actualOneCell x d n hn raw i s q))
    ((actualOneCell x d n hn raw i s (q+1)).comp
      (localRelativeD x d n hn (W x d n hn raw (insert i s)) q))

attribute [local irreducible] actualDefect

set_option maxHeartbeats 520000 in
/-- Inside the true intersection this is the +1 alternating-uncurry
representation of d(weight) ∧ a. Both local values are the checked readbacks. -/
theorem actualDefect_inside_chart (i : (P).partition.labels) (s : Finset (P).partition.labels)
    (q : ℕ) (a : localRelative x d n hn (W x d n hn raw (insert i s)) q)
    (p : W x d n hn raw (insert i s)) (z : E4)
    (hz : letI := capFilledChartedSpace x d n hn; z ∈ (extChartAt IF p).target) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let e := extChartAt IF p
    let f := fun v => (P).partition.weight i.val (J (e.symm v).val)
    let form := nativeCoordinate IF q a.val.val p
    nativeCoordinate IF (q+1)
        (relPull x d n hn (cellLe x d n hn raw i s) (q+1)
          (actualDefect x d n hn raw i s q a)).val.val p z =
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E4 ℂ
        ((fderivWithin ℝ f e.target z).smulRight (form z)) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI := (actualGC01Data x d n hn).atlas
  letI := (actualDoubleAtlasClasses (actualGC01Data x d n hn)).1
  let U := W x d n hn raw (insert i s)
  let h := cellLe x d n hn raw i s
  let w := fun y : U => (P).partition.weight i.val (J y.val)
  have hw : ContMDiff IF 𝓘(ℝ,ℝ) ∞ w :=
    ((P).partition.smooth i).comp
      ((actualFirstCopy_contMDiff x d n hn (actualGC01Data x d n hn)).comp contMDiff_subtype_val)
  let b := (relPull x d n hn h q (actualOneCell x d n hn raw i s q a)).val
  let c := (relPull x d n hn h (q+1)
    (actualOneCell x d n hn raw i s (q+1) (localRelativeD x d n hn U q a))).val
  have hb (y : U) : b.val y = w y • a.val.val y := by
    change (relPull x d n hn h q (actualOneCell x d n hn raw i s q a)).val.val y = _
    exact actualOneCell_inside x d n hn raw i s q a y
  have hc (y : U) : c.val y = w y • (nativeD IF q a.val).val y := by
    change (relPull x d n hn h (q+1)
      (actualOneCell x d n hn raw i s (q+1) (localRelativeD x d n hn U q a))).val.val y = _
    exact actualOneCell_inside x d n hn raw i s (q+1) (localRelativeD x d n hn U q a) y
  have he :
      (relPull x d n hn h (q+1) (actualDefect x d n hn raw i s q a)).val =
        nativeD IF q b + (-1 : ℂ) • c := by
    unfold actualDefect mapDiff
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add, map_smul, relPull_localRelativeD]
    rfl
  change nativeCoordinate IF (q+1)
    (relPull x d n hn h (q+1) (actualDefect x d n hn raw i s q a)).val.val p z = _
  rw [he]
  exact derivative_minus_weighted IF w hw q a.val b c hb hc p z hz

set_option maxHeartbeats 520000 in
/-- Both terms vanish off the same fixed weight support, with locality
used on d(T a) rather than a pointwise inference from T a=0. -/
theorem actualDefect_outside (i : (P).partition.labels) (s : Finset (P).partition.labels)
    (q : ℕ) (a : localRelative x d n hn (W x d n hn raw (insert i s)) q)
    (y : W x d n hn raw s)
    (hy : y ∉ tsupport (fun v : W x d n hn raw s =>
      (P).partition.weight i.val (J v.val))) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let b := (actualDefect x d n hn raw i s q a).val
    b.val y = (0 : TangentSpace IF y [⋀^Fin (q+1)]→L[ℝ] ℂ) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  let B := (actualOneCell x d n hn raw i s q a).val
  let C := (actualOneCell x d n hn raw i s (q+1)
      (localRelativeD x d n hn (W x d n hn raw (insert i s)) q a)).val
  have hzero : ∀ᶠ z in 𝓝 y, B.val z = 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with z hz
    exact actualOneCell_outside x d n hn raw i s q a z hz
  have hc : C.val y = 0 := actualOneCell_outside x d n hn raw i s (q+1) _ y hy
  unfold actualDefect mapDiff
  change (nativeD IF q B + (-1 : ℂ) • C).val y = 0
  exact defectZeroAt IF q B C y hzero hc

end Actual

#print axioms relPull_val
#print axioms relPull_localRelativeD
#print axioms actualDefect_inside_chart
#print axioms actualDefect_outside
end KnotHolonomy.ContractRevision20261117.SourceForward0306.DR02RelativeWeightDefect
