import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open scoped _root_.KnotHolonomy.ProofExecution20261113.S4RoundVolume

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.S4SmoothCoordinateL2Density

open Set Function MeasureTheory Manifold KnotHolonomy.ProofExecution20261113
open scoped Topology Manifold ContDiff ENNReal MeasureTheory BigOperators


private abbrev Sphere4 := S4StereographicMetric.S4
private abbrev Ambient5 := S4StereographicMetric.E5

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B235:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_f399c0a9f53b_B235_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B235" then
    IO.FS.withFile "B235_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def smoothReal : Subalgebra ℝ C(Sphere4, ℝ) where
  carrier := {f | ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (f : Sphere4 → ℝ)}
  mul_mem' := by
    intro f g hf hg
    exact hf.mul hg
  add_mem' := by
    intro f g hf hg
    exact hf.add hg
  zero_mem' := contMDiff_const
  one_mem' := contMDiff_const
  algebraMap_mem' r := by
    change ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun _ : Sphere4 => r)
    exact contMDiff_const

private theorem smoothReal_dense : Dense (smoothReal : Set C(Sphere4, ℝ)) := by
  have hInclude : ContMDiff (𝓡 4) 𝓘(ℝ, Ambient5) ∞ ((↑) : Sphere4 → Ambient5) :=
    contMDiff_coe_sphere
  have hSeparate : smoothReal.SeparatesPoints := by
    intro x y hxy
    classical
    have hne : ∃ i : Fin 5, (x : Ambient5) i ≠ (y : Ambient5) i := by
      by_contra! h
      apply hxy
      apply Subtype.ext
      exact PiLp.ext h
    obtain ⟨i, hi⟩ := hne
    let L : Ambient5 →L[ℝ] ℝ := EuclideanSpace.proj i
    let f : C(Sphere4, ℝ) := ⟨fun p => L p.val, L.continuous.comp continuous_subtype_val⟩
    have hf : f ∈ smoothReal := L.contDiff.contMDiff.comp hInclude
    exact ⟨(f : Sphere4 → ℝ), ⟨f, hf, rfl⟩, hi⟩
  intro f
  exact ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
    smoothReal hSeparate f

run_cmd recordBoundary "REAL_STONE_WEIERSTRASS_END"

private def smoothVector (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ C(Sphere4, F) where
  carrier := {f | ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ (f : Sphere4 → F)}
  zero_mem' := contMDiff_const
  add_mem' := by
    intro f g hf hg
    exact hf.add hg
  smul_mem' := by
    intro r f hf
    have h : ContDiff ℝ ∞ (fun v : F => r • v) := contDiff_const_smul r
    exact h.contMDiff.comp hf

/-- Real basis coordinates reduce the vector statement to scalar density in the same
uniform topology. The closed submodule contains every finite reconstruction. -/
private theorem smoothVector_dense (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] : Dense (smoothVector F : Set C(Sphere4, F)) := by
  classical
  let scalarLine (v : F) : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let lift (v : F) : C(Sphere4, ℝ) →L[ℝ] C(Sphere4, F) :=
    (scalarLine v).compLeftContinuous ℝ Sphere4
  have hLift (v : F) (g : C(Sphere4, ℝ)) :
      lift v g ∈ (smoothVector F).topologicalClosure := by
    have hSubset : lift v '' (smoothReal : Set C(Sphere4, ℝ)) ⊆ smoothVector F := by
      rintro _ ⟨f, hf, rfl⟩
      change ContMDiff (𝓡 4) 𝓘(ℝ, F) ∞ ((scalarLine v) ∘ (f : Sphere4 → ℝ))
      exact (scalarLine v).contDiff.contMDiff.comp hf
    exact closure_mono hSubset (mem_closure_image
      ((lift v).continuous.continuousAt : ContinuousAt (lift v) g) (smoothReal_dense g))
  intro f
  change f ∈ (smoothVector F).topologicalClosure
  let b := Module.finBasis ℝ F
  let g (i : Fin (Module.finrank ℝ F)) : C(Sphere4, ℝ) :=
    ((b.coord i).toContinuousLinearMap.compLeftContinuous ℝ Sphere4) f
  have hReconstruct : (∑ i, lift (b i) (g i)) = f := by
    ext p
    rw [ContinuousMap.sum_apply]
    change (∑ i, b.repr (f p) i • b i) = f p
    exact b.sum_repr (f p)
  rw [← hReconstruct]
  exact (smoothVector F).topologicalClosure.sum_mem (fun i _ => hLift (b i) (g i))

run_cmd recordBoundary "FINITE_COORDINATE_UNIFORM_DENSITY_END"

theorem smooth_coordinate_dense_actual_roundL2 :
    letI : IsFiniteMeasure S4RoundVolume.roundVolume :=
      S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1;
    ∀ n : ℕ,
      let model := EuclideanSpace ℂ (Fin n);
      let toLp := ContinuousMap.toLp (2 : ℝ≥0∞) S4RoundVolume.roundVolume ℂ
        (E := model);
      Dense {f : C(S4StereographicMetric.S4, model) |
        ContMDiff (𝓡 4) 𝓘(ℝ, model) ∞
          (f : S4StereographicMetric.S4 → model)} ∧
      Dense {z : Lp model 2 S4RoundVolume.roundVolume |
        ∃ f : C(S4StereographicMetric.S4, model),
          ContMDiff (𝓡 4) 𝓘(ℝ, model) ∞
            (f : S4StereographicMetric.S4 → model) ∧ toLp f = z} := by
  letI : IsFiniteMeasure S4RoundVolume.roundVolume :=
    S4OutwardRoundVolumeMeasure.roundVolume_finite_open_positive.1
  intro n
  dsimp only
  let model := EuclideanSpace ℂ (Fin n)
  letI : FiniteDimensional ℝ model := FiniteDimensional.trans ℝ ℂ model
  have hUniform : Dense (smoothVector model : Set C(Sphere4, model)) :=
    smoothVector_dense model
  refine ⟨hUniform, ?_⟩
  let μ := S4RoundVolume.roundVolume
  letI : μ.WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure μ
  let T : C(Sphere4, model) →L[ℂ] Lp model 2 μ := ContinuousMap.toLp 2 μ ℂ
  have hT : DenseRange T :=
    ContinuousMap.toLp_denseRange (E := model) (μ := μ) (p := 2) ℂ (by simp)
  refine (hT.dense_image T.continuous hUniform).mono ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, hf, rfl⟩

run_cmd recordBoundary "ACTUAL_ROUND_L2_DENSITY_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SmoothCoordinateL2Density
