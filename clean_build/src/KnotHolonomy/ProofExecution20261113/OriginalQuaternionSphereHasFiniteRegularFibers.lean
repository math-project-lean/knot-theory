import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import KnotHolonomy.ProofExecution20261113.OriginalSU2MaurerCartanCubicInPositiveQuaternionCoordinates

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

namespace KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasFiniteRegularFibers

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B797:{stage}:NOT_PASS {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7b114fc11bf3_B797_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B797" then
    IO.FS.withFile "B797_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else
    pure ()

run_cmd recordBoundary "IMPORTS_READY"

open MeasureTheory
open scoped _root_.Topology

private abbrev Q3 := EuclideanSpace ℝ (Fin 3)
private abbrev S3 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)

private def sphereChart (s : S3) : OpenPartialHomeomorph S3 Q3 := chartAt Q3 s

private theorem extendedChart (s : S3) :
    (extChartAt (𝓡 3) s : S3 → Q3) = sphereChart s := rfl

private theorem extendedChartInverse (s : S3) :
    ((extChartAt (𝓡 3) s).symm : Q3 → S3) = (sphereChart s).symm := rfl

private theorem fullModel : Set.range (𝓡 3 : Q3 → Q3) = Set.univ :=
  Set.range_id

private theorem extendedTarget (s : S3) :
    (extChartAt (𝓡 3) s).target = (sphereChart s).target := by
  rw [extChartAt_target, fullModel, inter_univ]
  rfl

private def coordinates (f : S3 → S3) (s t : S3) : Q3 → Q3 :=
  (sphereChart t) ∘ (f ∘ (sphereChart s).symm)

private def coordinateDomain (f : S3 → S3) (s t : S3) : Set Q3 :=
  (sphereChart s).target ∩ (sphereChart s).symm ⁻¹' (f ⁻¹' (sphereChart t).source)

private theorem coordinateDomainOpen (f : S3 → S3) (s t : S3) (hf : Continuous f) :
    IsOpen (coordinateDomain f s t) :=
  (sphereChart s).isOpen_inter_preimage_symm ((sphereChart t).open_source.preimage hf)

private theorem inverseChartSmooth (s : S3) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (sphereChart s).symm (sphereChart s).target := by
  simpa only [extendedTarget, extendedChartInverse] using
    (contMDiffOn_extChartAt_symm (I := (𝓡 3)) (n := ∞) s)

private theorem chartSmooth (t : S3) :
    ContMDiffOn (𝓡 3) (𝓡 3) ∞ (sphereChart t) (sphereChart t).source := by
  have hh : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) t) (sphereChart t).source :=
    contMDiffOn_extChartAt
  rwa [extendedChart] at hh

private theorem coordinateSmooth (f : S3 → S3) (s t : S3)
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) :
    ContDiffOn ℝ ∞ (coordinates f s t) (coordinateDomain f s t) := by
  apply ContMDiffOn.contDiffOn
  exact (chartSmooth t).comp
    (hf.comp_contMDiffOn ((inverseChartSmooth s).mono inter_subset_left)) (fun _ hy => hy.2)

private theorem coordinateMembership (f : S3 → S3) {s t x : S3}
    (hs : x ∈ (sphereChart s).source) (ht : f x ∈ (sphereChart t).source) :
    sphereChart s x ∈ coordinateDomain f s t := by
  refine ⟨(sphereChart s).map_source hs, ?_⟩
  change f ((sphereChart s).symm (sphereChart s x)) ∈ (sphereChart t).source
  rwa [(sphereChart s).left_inv hs]

private theorem coordinateValue (f : S3 → S3) {s t x : S3}
    (hx : x ∈ (sphereChart s).source) :
    coordinates f s t (sphereChart s x) = sphereChart t (f x) := by
  unfold coordinates
  simp only [Function.comp_apply, (sphereChart s).left_inv hx]

private theorem vectorDerivative (f : Q3 → Q3) (u : Q3) :
    (mfderiv (𝓡 3) (𝓡 3) f u : Q3 →L[ℝ] Q3) = fderiv ℝ f u := by
  rw [mfderiv_eq_fderiv]
  ext v
  rfl

private theorem coordinateRegular (f : S3 → S3) (s t : S3)
    (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f) {u : Q3} (hu : u ∈ coordinateDomain f s t)
    (hRegular : Function.Bijective (fderiv ℝ (coordinates f s t) u)) :
    Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f ((sphereChart s).symm u)) := by
  let p := (sphereChart s).symm u
  have hsM : MDifferentiableAt (𝓡 3) (𝓡 3) (sphereChart s).symm u :=
    (((inverseChartSmooth s) u hu.1).contMDiffAt ((sphereChart s).open_target.mem_nhds hu.1)).mdifferentiableAt
      (by simp)
  have htM : MDifferentiableAt (𝓡 3) (𝓡 3) (sphereChart t) (f p) := by
    have h : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (extChartAt (𝓡 3) t) (f p) :=
      contMDiffAt_extChartAt' hu.2
    rw [extendedChart] at h
    exact h.mdifferentiableAt (by simp)
  have hfM : MDifferentiableAt (𝓡 3) (𝓡 3) f p := hf.contMDiffAt.mdifferentiableAt (by simp)
  let L := mfderiv (𝓡 3) (𝓡 3) (sphereChart s).symm u
  let M := mfderiv (𝓡 3) (𝓡 3) f p
  let R := mfderiv (𝓡 3) (𝓡 3) (sphereChart t) (f p)
  have hL : Function.Bijective L := by
    have hu' : u ∈ (extChartAt (𝓡 3) s).target := by rw [extendedTarget]; exact hu.1
    have hi : (mfderivWithin (𝓡 3) (𝓡 3)
        ((extChartAt (𝓡 3) s).symm : Q3 → S3) (Set.range (𝓡 3 : Q3 → Q3)) u).IsInvertible :=
      isInvertible_mfderivWithin_extChartAt_symm (I := (𝓡 3)) (x := s) hu'
    rw [fullModel, mfderivWithin_univ, extendedChartInverse] at hi
    exact hi.bijective
  have hR : Function.Bijective R := by
    have ht' : f p ∈ (extChartAt (𝓡 3) t).source := by rw [extChartAt_source]; exact hu.2
    have hi : (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) t : S3 → Q3) (f p)).IsInvertible :=
      isInvertible_mfderiv_extChartAt (I := (𝓡 3)) (x := t) ht'
    rw [extendedChart] at hi
    exact hi.bijective
  have hComp : fderiv ℝ (coordinates f s t) u = R.comp (M.comp L) := by
    rw [← vectorDerivative]
    calc
      _ = R.comp (mfderiv (𝓡 3) (𝓡 3) (f ∘ (sphereChart s).symm) u) :=
        mfderiv_comp u htM (hfM.comp u hsM)
      _ = _ := congrArg (fun T => R.comp T) (mfderiv_comp u hfM hsM)
  rw [hComp] at hRegular
  have hFun : Function.Bijective ((R : Q3 → Q3) ∘ (M : Q3 → Q3) ∘ (L : Q3 → Q3)) := hRegular
  have hMiddle : Function.Bijective ((M : Q3 → Q3) ∘ (L : Q3 → Q3)) :=
    (Function.Bijective.of_comp_iff' hR ((M : Q3 → Q3) ∘ (L : Q3 → Q3))).1 hFun
  exact (Function.Bijective.of_comp_iff (M : Q3 → Q3) hL).1 hMiddle

private def coordinateEquiv (f : S3 → S3) (s t : S3) (u : Q3)
    (h : (fderiv ℝ (coordinates f s t) u).det ≠ 0) : Q3 ≃L[ℝ] Q3 :=
  ((fderiv ℝ (coordinates f s t) u).toLinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr h)).toContinuousLinearEquiv

private theorem coordinateEquiv_apply (f : S3 → S3) (s t : S3) (u : Q3)
    (h : (fderiv ℝ (coordinates f s t) u).det ≠ 0) (v : Q3) :
    coordinateEquiv f s t u h v = fderiv ℝ (coordinates f s t) u v :=
  LinearMap.equivOfIsUnitDet_apply (isUnit_iff_ne_zero.mpr h) v

run_cmd recordBoundary "ORIGINAL_QUATERNION_CHARTS_AND_CHAIN_RULE"

private theorem localSheet (f : S3 → S3) (s t x : S3) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (hx : x ∈ (sphereChart s).source) (hxf : f x ∈ (sphereChart t).source)
    (hRegular : (fderiv ℝ (coordinates f s t) (sphereChart s x)).det ≠ 0) :
    ∃ e : OpenPartialHomeomorph S3 S3, x ∈ e.source ∧ f x ∈ e.target ∧ EqOn e f e.source := by
  let u := sphereChart s x
  let D := coordinateDomain f s t
  have hD : IsOpen D := coordinateDomainOpen f s t hf.continuous
  have hu : u ∈ D := coordinateMembership f hx hxf
  have hSmooth : ContDiffAt ℝ ∞ (coordinates f s t) u :=
    ((coordinateSmooth f s t hf) u hu).contDiffAt (hD.mem_nhds hu)
  let L := coordinateEquiv f s t u hRegular
  have hL : L.toContinuousLinearMap = fderiv ℝ (coordinates f s t) u := by
    apply ContinuousLinearMap.ext
    intro v
    exact coordinateEquiv_apply f s t u hRegular v
  have hDiff : HasFDerivAt (coordinates f s t) L.toContinuousLinearMap u := by
    rw [hL]
    exact (hSmooth.differentiableAt (by simp)).hasFDerivAt
  let p := hSmooth.toOpenPartialHomeomorph (coordinates f s t) hDiff (by simp)
  let q := p.restr D
  let e := ((sphereChart s).trans q).trans (sphereChart t).symm
  have hp : u ∈ p.source := hSmooth.mem_toOpenPartialHomeomorph_source hDiff (by simp)
  have hq : u ∈ q.source := by rw [show q.source = p.source ∩ D from p.restr_source' D hD]; exact ⟨hp,hu⟩
  have hxE : x ∈ e.source := by
    rw [show e.source = ((sphereChart s).trans q).source ∩
      ((sphereChart s).trans q) ⁻¹' (sphereChart t).target from OpenPartialHomeomorph.trans_source _ _]
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      exact ⟨hx,hq⟩
    · change coordinates f s t (sphereChart s x) ∈ (sphereChart t).target
      rw [coordinateValue f hx]
      exact (sphereChart t).map_source hxf
  have he : EqOn e f e.source := by
    intro z hz
    have hz₁ : z ∈ (sphereChart s).source := hz.1.1
    have hz₂ : sphereChart s z ∈ D := by
      have hqz : sphereChart s z ∈ q.source := hz.1.2
      rw [show q.source = p.source ∩ D from p.restr_source' D hD] at hqz
      exact hqz.2
    have hzt : f z ∈ (sphereChart t).source := by
      have hi : f ((sphereChart s).symm (sphereChart s z)) ∈ (sphereChart t).source := hz₂.2
      rwa [(sphereChart s).left_inv hz₁] at hi
    change (sphereChart t).symm (coordinates f s t (sphereChart s z)) = f z
    rw [coordinateValue f hz₁]
    exact (sphereChart t).left_inv hzt
  exact ⟨e, hxE, he hxE ▸ e.map_source hxE, he⟩

private theorem finiteFiberOfSheets (f : S3 → S3) (y : S3) (hf : Continuous f)
    (hSheet : ∀ x : S3, f x = y → ∃ e : OpenPartialHomeomorph S3 S3,
      x ∈ e.source ∧ y ∈ e.target ∧ EqOn e f e.source) : (f ⁻¹' {y}).Finite := by
  classical
  let _ : CompactSpace S3 := (isCompact_iff_compactSpace.mp (isCompact_sphere _ _))
  let K := f ⁻¹' {y}
  have hK : IsCompact K := (isClosed_singleton.preimage hf).isCompact
  let sheet (x : K) := Classical.choose (hSheet x.1 (mem_singleton_iff.mp x.2))
  have hSheetSpec (x : K) : x.1 ∈ (sheet x).source ∧ y ∈ (sheet x).target ∧ EqOn (sheet x) f (sheet x).source :=
    Classical.choose_spec (hSheet x.1 (mem_singleton_iff.mp x.2))
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun x : K => (sheet x).source) (fun x => (sheet x).open_source)
    (fun p hp => mem_iUnion.2 ⟨⟨p,hp⟩,(hSheetSpec ⟨p,hp⟩).1⟩)
  refine (T.finite_toSet.image (Subtype.val : K → S3)).subset ?_
  intro p hp
  obtain ⟨q, hq, hqp⟩ := mem_iUnion₂.mp (hT hp)
  have hqSpec := hSheetSpec q
  have hpq : sheet q q.1 = sheet q p := by
    rw [hqSpec.2.2 hqSpec.1, hqSpec.2.2 hqp, mem_singleton_iff.mp q.2, mem_singleton_iff.mp hp]
  exact ⟨q,hq,(sheet q).injOn hqSpec.1 hqp hpq⟩

run_cmd recordBoundary "ACTUAL_OPEN_LOCAL_SHEETS_AND_COMPACT_FIBERS"



set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem original_quaternion_sphere_has_finite_regular_fibers :
let S := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1);
∀ (f : S → S) (U : Set S), ContMDiff (𝓡 3) (𝓡 3) ∞ f →
  IsOpen U → U.Nonempty →
  ∃ y ∈ U, (f ⁻¹' {y}).Finite ∧
    ∀ x : S, f x = y →
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x) ∧
      ∃ e : OpenPartialHomeomorph S S,
        x ∈ e.source ∧ y ∈ e.target ∧ EqOn e f e.source := by
  intro S f U hf hU hNonempty
  classical
  let _ : CompactSpace S3 := (isCompact_iff_compactSpace.mp (isCompact_sphere _ _))
  obtain ⟨t, ht⟩ := hNonempty
  let T : Set Q3 := sphereChart t '' (U ∩ (sphereChart t).source)
  have hT : IsOpen T := (sphereChart t).isOpen_image_of_subset_source (hU.inter (sphereChart t).open_source)
    inter_subset_right
  have hTN : T.Nonempty := ⟨sphereChart t t, t, ⟨ht, mem_chart_source Q3 t⟩, rfl⟩
  obtain ⟨charts, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set S3)).elim_finite_subcover
    (fun p => (sphereChart p).source) (fun p => (sphereChart p).open_source)
    (fun p _ => mem_iUnion.2 ⟨p, mem_chart_source Q3 p⟩)
  let exceptional (s : S3) : Set Q3 :=
    {u | u ∈ coordinateDomain f s t ∧ (fderiv ℝ (coordinates f s t) u).det = 0}
  have hNull (s : S3) : volume (coordinates f s t '' exceptional s) = 0 := by
    apply MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero
      (f' := fun u => fderiv ℝ (coordinates f s t) u) (volume : Measure Q3)
    · intro u hu
      have hs : DifferentiableAt ℝ (coordinates f s t) u :=
        (((coordinateSmooth f s t hf) u hu.1).contDiffAt
          ((coordinateDomainOpen f s t hf.continuous).mem_nhds hu.1)).differentiableAt (by simp)
      exact hs.hasFDerivAt.hasFDerivWithinAt
    · exact fun _ hu => hu.2
  let bad := ⋃ s : ↥charts, coordinates f s.1 t '' exceptional s.1
  have hb : volume bad = 0 := MeasureTheory.measure_iUnion_null (fun s : ↥charts => hNull s.1)
  have hGood : ∃ z ∈ T, z ∉ bad := by
    by_contra! h
    have hm : volume T ≤ 0 := hb ▸ measure_mono h
    exact (not_lt_of_ge hm) (hT.measure_pos volume hTN)
  obtain ⟨z, hz, hGood⟩ := hGood
  obtain ⟨y, hy, rfl⟩ := hz
  run_tac do liftM (recordBoundary "ACTUAL_CHART_SARD_AND_POSITIVE_OPEN_TARGET")
  have hEach (x : S3) (hx : f x = y) :
      Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f x) ∧
      ∃ e : OpenPartialHomeomorph S3 S3, x ∈ e.source ∧ y ∈ e.target ∧ EqOn e f e.source := by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (hC (mem_univ x))
    have hxt : f x ∈ (sphereChart t).source := hx ▸ hy.2
    have hu : sphereChart s x ∈ coordinateDomain f s t := coordinateMembership f hxs hxt
    have hDet : (fderiv ℝ (coordinates f s t) (sphereChart s x)).det ≠ 0 := by
      intro hZero
      apply hGood
      apply mem_iUnion.2
      refine ⟨⟨s,hs⟩, sphereChart s x, ⟨hu,hZero⟩, ?_⟩
      rw [coordinateValue f hxs, hx]
    have hBij : Function.Bijective (fderiv ℝ (coordinates f s t) (sphereChart s x)) := by
      have hFn : (coordinateEquiv f s t (sphereChart s x) hDet : Q3 → Q3) =
          fderiv ℝ (coordinates f s t) (sphereChart s x) :=
        funext (coordinateEquiv_apply f s t (sphereChart s x) hDet)
      rw [← hFn]
      exact (coordinateEquiv f s t (sphereChart s x) hDet).bijective
    refine ⟨?_, ?_⟩
    · exact Eq.mp
        (congrArg (fun p : S3 => Function.Bijective (mfderiv (𝓡 3) (𝓡 3) f p))
          ((sphereChart s).left_inv hxs))
        (coordinateRegular f s t hf hu hBij)
    · obtain ⟨e, he, ht, hEq⟩ := localSheet f s t x hf hxs hxt hDet
      exact ⟨e, he, hx ▸ ht, hEq⟩
  exact ⟨y, hy.1, finiteFiberOfSheets f y hf.continuous (fun x hx => (hEach x hx).2), hEach⟩


run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalQuaternionSphereHasFiniteRegularFibers
