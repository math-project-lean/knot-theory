import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
import KnotHolonomy.ProofExecution20261113.S4ProjectorFrames
import KnotHolonomy.ProofExecution20261113.S4AmbientClifford
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.InnerProductSpace.PiL2
import KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory

noncomputable section

open Manifold Module Bundle Set
open KnotHolonomy.ProofExecution20261113
open scoped Manifold InnerProductSpace BigOperators ContDiff Matrix ComplexConjugate

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinUnitaryColumnsNamespaced

/-- The original Euclidean inner product inherited by both fixed-point submodules. -/
@[instance_reducible] def nativeSpinH4InnerProductSpace : InnerProductSpace ℂ S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)

end KnotHolonomy.ProofExecution20261113.S4NativeSpinUnitaryColumnsNamespaced

attribute [local instance] KnotHolonomy.ProofExecution20261113.S4NativeSpinUnitaryColumnsNamespaced.nativeSpinH4InnerProductSpace

namespace KnotHolonomy.ProofExecution20261113.S4NativeSpinUnitaryColumnsNamespaced

open S4NativeSpinBundles S4LocalTwistedCharts

private abbrev S4 := S4StereographicMetric.S4

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B226:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_29ea8b9a36ff_B226_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B226" then
    IO.FS.withFile "B226_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem plus_column_smooth (a : S4) (i : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' H2 p
        ((plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i))) (plusChart a).baseSet := by
  let e := plusChart a
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  have hInv := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hp
  have hConst : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (EuclideanSpace.basisFun (Fin 2) ℂ i)) p := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := EuclideanSpace.basisFun (Fin 2) ℂ i) (x := p))
  apply (hInv.clm_bundle_apply hConst).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  congr 1
  rw [e.symmL_apply hq, e.symmL_apply hq]

private theorem minus_column_smooth (a : S4) (i : Fin 2) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun p : S4 => Bundle.TotalSpace.mk' H2 p
        ((minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i))) (minusChart a).baseSet := by
  let e := minusChart a
  intro p hp
  apply ContMDiffAt.contMDiffWithinAt
  have hInv := e.contMDiffAt_symmL (𝕜 := ℝ) (IB := 𝓡 4) (n := ∞) hp
  have hConst : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, H2)) ∞
      (fun q : S4 => Bundle.TotalSpace.mk' H2 q (EuclideanSpace.basisFun (Fin 2) ℂ i)) p := by
    rw [Bundle.contMDiffAt_section]
    simpa using (contMDiffAt_const (I := 𝓡 4) (c := EuclideanSpace.basisFun (Fin 2) ℂ i) (x := p))
  apply (hInv.clm_bundle_apply hConst).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp] with q hq
  congr 1
  rw [e.symmL_apply hq, e.symmL_apply hq]

run_cmd recordBoundary "LITERAL_COLUMNS_SMOOTH_END"

set_option backward.isDefEq.respectTransparency true in
private theorem norm_inverse_of_frame (P : S4 → Mat4) [FiberBundle H2 (NativeFiber P)]
    (e : Bundle.Trivialization H2 (Bundle.TotalSpace.proj : Bundle.TotalSpace H2 (NativeFiber P) → S4))
    [e.IsLinear ℂ] (p : S4) (hp : p ∈ e.baseSet) (F : Mat42)
    (hLeft : Fᴴ * F = 1) (hRight : F * Fᴴ = P p)
    (hNorm : ∀ z : H2, ‖frameForward F z‖ = ‖z‖)
    (hChart : ∀ v : NativeFiber P p,
      (e (Bundle.TotalSpace.mk' H2 p v)).2 = frameBackward F (v : H4))
    (z : H2) : ‖e.symmL ℂ p z‖ = ‖z‖ := by
  let v : NativeFiber P p := frameFiberEquiv F (P p) hLeft hRight z
  have hv : (v : H4) = frameForward F z := rfl
  have hBackward : frameBackward F (v : H4) = z :=
    (congrArg (frameBackward F) hv).trans ((frame_inverse F (P p) hLeft hRight).1 z)
  have hForward : (e (Bundle.TotalSpace.mk' H2 p v)).2 = z := (hChart v).trans hBackward
  have hInverse : e.symmL ℂ p z = v := by
    calc
      _ = e.symm p z := e.symmL_apply hp z
      _ = e.symm p (e (Bundle.TotalSpace.mk' H2 p v)).2 :=
        congrArg (e.symm p) hForward.symm
      _ = v := e.symm_apply_apply_mk hp v
  calc
    ‖e.symmL ℂ p z‖ = ‖v‖ := congrArg (fun w : NativeFiber P p => ‖w‖) hInverse
    _ = ‖frameForward F z‖ := congrArg (fun w : H4 => ‖w‖) hv
    _ = ‖z‖ := hNorm z

run_cmd recordBoundary "FRAME_INVERSE_NORM_END"

private theorem plus_chart_inverse_norm (a p : S4) (hp : p ∈ (plusChart a).baseSet) (z : H2) :
    ‖(plusChart a).symmL ℂ p z‖ = ‖z‖ := by
  classical
  by_cases ha : a ∈ S4ProjectorFrames.UN
  · have he : plusChart a = nativeNorth S4AmbientClifford.Pplus actualPlusAtlas := by
      change (if a ∈ S4ProjectorFrames.UN then nativeNorth S4AmbientClifford.Pplus actualPlusAtlas
        else nativeSouth S4AmbientClifford.Pplus actualPlusAtlas) = _
      rw [ite_eq_left ha]
    have hBase : (plusChart a).baseSet = S4ProjectorFrames.UN := by rw [he]; rfl
    have hpN : p ∈ S4ProjectorFrames.UN := hBase ▸ hp
    have hId := S4ProjectorFrames.frame_identities.1 p hpN
    refine norm_inverse_of_frame S4AmbientClifford.Pplus (plusChart a) p hp (S4ProjectorFrames.FNplus p)
      hId.1 hId.2.1 (fun w => ((S4ProjectorFrames.frame_isometries_surjectivity.1 p hpN).1 w).1) ?_ z
    intro v
    rw [he]
    rfl
  · have he : plusChart a = nativeSouth S4AmbientClifford.Pplus actualPlusAtlas := by
      change (if a ∈ S4ProjectorFrames.UN then nativeNorth S4AmbientClifford.Pplus actualPlusAtlas
        else nativeSouth S4AmbientClifford.Pplus actualPlusAtlas) = _
      rw [ite_eq_right ha]
    have hBase : (plusChart a).baseSet = S4ProjectorFrames.US := by rw [he]; rfl
    have hpS : p ∈ S4ProjectorFrames.US := hBase ▸ hp
    have hId := S4ProjectorFrames.frame_identities.2 p hpS
    refine norm_inverse_of_frame S4AmbientClifford.Pplus (plusChart a) p hp (S4ProjectorFrames.FSplus p)
      hId.1 hId.2.1 (fun w => ((S4ProjectorFrames.frame_isometries_surjectivity.2 p hpS).1 w).1) ?_ z
    intro v
    rw [he]
    rfl

run_cmd recordBoundary "PLUS_CHART_ISOMETRY_END"

private theorem minus_chart_inverse_norm (a p : S4) (hp : p ∈ (minusChart a).baseSet) (z : H2) :
    ‖(minusChart a).symmL ℂ p z‖ = ‖z‖ := by
  classical
  by_cases ha : a ∈ S4ProjectorFrames.UN
  · have he : minusChart a = nativeNorth S4AmbientClifford.Pminus actualMinusAtlas := by
      change (if a ∈ S4ProjectorFrames.UN then nativeNorth S4AmbientClifford.Pminus actualMinusAtlas
        else nativeSouth S4AmbientClifford.Pminus actualMinusAtlas) = _
      rw [ite_eq_left ha]
    have hBase : (minusChart a).baseSet = S4ProjectorFrames.UN := by rw [he]; rfl
    have hpN : p ∈ S4ProjectorFrames.UN := hBase ▸ hp
    have hId := S4ProjectorFrames.frame_identities.1 p hpN
    refine norm_inverse_of_frame S4AmbientClifford.Pminus (minusChart a) p hp (S4ProjectorFrames.FNminus p)
      hId.2.2.2.1 hId.2.2.2.2.1 (fun w => ((S4ProjectorFrames.frame_isometries_surjectivity.1 p hpN).1 w).2) ?_ z
    intro v
    rw [he]
    rfl
  · have he : minusChart a = nativeSouth S4AmbientClifford.Pminus actualMinusAtlas := by
      change (if a ∈ S4ProjectorFrames.UN then nativeNorth S4AmbientClifford.Pminus actualMinusAtlas
        else nativeSouth S4AmbientClifford.Pminus actualMinusAtlas) = _
      rw [ite_eq_right ha]
    have hBase : (minusChart a).baseSet = S4ProjectorFrames.US := by rw [he]; rfl
    have hpS : p ∈ S4ProjectorFrames.US := hBase ▸ hp
    have hId := S4ProjectorFrames.frame_identities.2 p hpS
    refine norm_inverse_of_frame S4AmbientClifford.Pminus (minusChart a) p hp (S4ProjectorFrames.FSminus p)
      hId.2.2.2.1 hId.2.2.2.2.1 (fun w => ((S4ProjectorFrames.frame_isometries_surjectivity.2 p hpS).1 w).2) ?_ z
    intro v
    rw [he]
    rfl

run_cmd recordBoundary "ORIGINAL_CHART_ISOMETRIES_END"

private theorem unitary_columns {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (f : H2 ≃L[ℂ] V) (L : H2 →L[ℂ] V) (hf : ⇑f = ⇑L)
    (hNorm : ∀ z : H2, ‖L z‖ = ‖z‖) :
    let s := fun i : Fin 2 => L (EuclideanSpace.basisFun (Fin 2) ℂ i);
    Orthonormal ℂ s ∧ ∀ z : V, (∑ i : Fin 2, inner ℂ (s i) z • s i) = z := by
  dsimp only
  let g : H2 ≃ₗᵢ[ℂ] V :=
    { f.toLinearEquiv with
      norm_map' := fun z => by
        change ‖f z‖ = ‖z‖
        rw [congrFun hf z]
        exact hNorm z }
  let b := (EuclideanSpace.basisFun (Fin 2) ℂ).map g
  have hb (i : Fin 2) : b i = L (EuclideanSpace.basisFun (Fin 2) ℂ i) :=
    congrFun hf (EuclideanSpace.basisFun (Fin 2) ℂ i)
  have hBasis : (fun i : Fin 2 => L (EuclideanSpace.basisFun (Fin 2) ℂ i)) = ⇑b :=
    funext fun i => (hb i).symm
  refine ⟨hBasis.symm ▸ b.orthonormal, ?_⟩
  intro z
  simpa only [hb] using b.sum_repr' z

theorem plus_chart_unitary_columns :
  ∀ (a : S4StereographicMetric.S4),
  let e := S4LocalTwistedCharts.plusChart a;
  let s := fun (i : Fin 2) (p : S4StereographicMetric.S4) =>
    e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i);
  (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, S4NativeSpinBundles.H2)) ∞
    (fun p : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 p (s i p))
    e.baseSet) ∧
  (∀ (p : S4StereographicMetric.S4), p ∈ e.baseSet →
    Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    ∀ z : S4NativeSpinBundles.NativePlus p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) := by
  intro a
  dsimp only
  refine ⟨plus_column_smooth a, ?_⟩
  intro p hp
  let e := plusChart a
  exact unitary_columns (e.continuousLinearEquivAt ℂ p hp).symm (e.symmL ℂ p)
    (e.symm_continuousLinearEquivAt_eq hp) (plus_chart_inverse_norm a p hp)

theorem minus_chart_unitary_columns :
  ∀ (a : S4StereographicMetric.S4),
  let e := S4LocalTwistedCharts.minusChart a;
  let s := fun (i : Fin 2) (p : S4StereographicMetric.S4) =>
    e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ i);
  (∀ i : Fin 2, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, S4NativeSpinBundles.H2)) ∞
    (fun p : S4StereographicMetric.S4 => Bundle.TotalSpace.mk' S4NativeSpinBundles.H2 p (s i p))
    e.baseSet) ∧
  (∀ (p : S4StereographicMetric.S4), p ∈ e.baseSet →
    Orthonormal ℂ (fun i : Fin 2 => s i p) ∧
    ∀ z : S4NativeSpinBundles.NativeMinus p, (∑ i : Fin 2, inner ℂ (s i p) z • s i p) = z) := by
  intro a
  dsimp only
  refine ⟨minus_column_smooth a, ?_⟩
  intro p hp
  let e := minusChart a
  exact unitary_columns (e.continuousLinearEquivAt ℂ p hp).symm (e.symmL ℂ p)
    (e.symm_continuousLinearEquivAt_eq hp) (minus_chart_inverse_norm a p hp)

run_cmd recordBoundary "UNITARY_COLUMNS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4NativeSpinUnitaryColumnsNamespaced
