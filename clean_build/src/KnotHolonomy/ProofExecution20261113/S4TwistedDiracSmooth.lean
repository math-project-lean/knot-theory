import KnotHolonomy.ProofExecution20261113.S4TwistedDirac
import KnotHolonomy.ProofExecution20261113.S4TwistedCovariantDerivativeRegularity
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
set_option Elab.async false
-- Append observable boundary rows in the queue work directory during batch runs.
-- In resident mode the worker directory has its own Lean notification stream.
private def b162Boundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B162:{stage}:NOT_PASS {stamp}"
  if (← IO.Process.getCurrentDir).fileName == some "s" then
    IO.FS.withFile ".lake/build/log_a094a42f7d49_B162_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd b162Boundary "AFTER_IMPORTS"

open Set Function Bundle Manifold Topology Filter Module
open scoped BigOperators InnerProductSpace Manifold ContDiff Topology TensorProduct
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4NativeSpinBundles S4LocalTwistedCharts S4TwistedTensorPrebundleFactory S4TwistedComplexVectorBundle
private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev S4 := S4StereographicMetric.S4
universe u

run_cmd b162Boundary "OPEN_SCOPE_READY"

-- The actual chart extension and orthogonal projection in the ambient model.
private def chartExtension (p₀ : S4) : E5 → E4 :=
  fun x => (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-p₀))).repr (stereoToFun ((-p₀ : S4) : E5) x)

run_cmd b162Boundary "CHART_EXTENSION_DEF_DONE"

private theorem chartExtension_eq_chart (p₀ q : S4) :
    chartExtension p₀ (q : E5) = chartAt E4 p₀ q := by
  rfl

run_cmd b162Boundary "CHART_EXTENSION_RFL_DONE"

private theorem chartExtension_smooth_at (p₀ q : S4)
    (hq : q ∈ (chartAt E4 p₀).source) :
    ContDiffAt ℝ ∞ (chartExtension p₀) (q : E5) := by
  have hne : innerSL ℝ ((-p₀ : S4) : E5) (q : E5) ≠ 1 := by
    have hqne : q ≠ -p₀ := by
      change q ∈ (stereographic' 4 (-p₀)).source at hq
      simpa using hq
    simpa [innerSL_apply_apply, real_inner_comm] using
      (mt (sphere_ext_iff q (-p₀)).2 hqne)
  have hopen : IsOpen {x : E5 | innerSL ℝ ((-p₀ : S4) : E5) x ≠ 1} :=
    (isOpen_ne : IsOpen {y : ℝ | y ≠ 1}).preimage
      (innerSL ℝ ((-p₀ : S4) : E5)).continuous
  have hs : ContDiffAt ℝ ∞ (stereoToFun ((-p₀ : S4) : E5)) (q : E5) :=
    (contDiffOn_stereoToFun (n := ∞)).contDiffAt (hopen.mem_nhds hne)
  exact ((OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) 4
    (ne_zero_of_mem_unit_sphere (-p₀))).repr.contDiff.contDiffAt.comp (q : E5) hs)

run_cmd b162Boundary "CHART_EXTENSION_SMOOTH_DONE"

private def ambientProjection (q : S4) : E5 →L[ℝ] E5 :=
  ContinuousLinearMap.id ℝ E5 - (innerSL ℝ (q : E5)).smulRight (q : E5)

private theorem ambientProjection_apply (q : S4) (z : E5) :
    ambientProjection q z = z - (inner ℝ (q : E5) z) • (q : E5) := by
  rfl

run_cmd b162Boundary "AMBIENT_PROJECTION_VALUE_DONE"

private theorem ambientProjection_smooth :
    ContMDiff (𝓡 4) 𝓘(ℝ, E5 →L[ℝ] E5) ∞ ambientProjection := by
  have hi : ContMDiff (𝓡 4) 𝓘(ℝ, E5) ∞ ((↑) : S4 → E5) :=
    contMDiff_coe_sphere
  have hinner : ContMDiff (𝓡 4) 𝓘(ℝ, E5 →L[ℝ] ℝ) ∞
      (fun q : S4 => innerSL ℝ (q : E5)) := by
    exact (innerSL ℝ (E := E5)).contDiff.contMDiff.comp hi
  have hrank : ContMDiff (𝓡 4) 𝓘(ℝ, E5 →L[ℝ] E5) ∞
      (fun q : S4 => (innerSL ℝ (q : E5)).smulRight (q : E5)) := by
    have hb : ContDiff ℝ ∞
        (fun x : E5 => (innerSL ℝ x).smulRight x) :=
      (innerSL ℝ (E := E5)).contDiff.smulRight contDiff_id
    exact hb.contMDiff.comp hi
  exact contMDiff_const.sub hrank

run_cmd b162Boundary "AMBIENT_PROJECTION_SMOOTH_DONE"

-- Phase C: the native target trivialization is the derivative of the
-- actual stereographic chart, and the projection is the B126 projection.
private theorem projection_in_chart (p₀ q : S4)
    (hq : q ∈ (chartAt E4 p₀).source) (z : E5) :
    (trivializationAt E4 (TangentSpace (𝓡 4)) p₀).continuousLinearMapAt ℝ q
      (KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection.tangentProjection q z) =
    fderiv ℝ (chartExtension p₀) (q : E5) (ambientProjection q z) := by
  have heq : (extChartAt (𝓡 4) p₀ : S4 → E4) =
      chartExtension p₀ ∘ ((↑) : S4 → E5) := by
    funext x
    simpa [Function.comp_def, extChartAt] using (chartExtension_eq_chart p₀ x).symm
  have hc : MDifferentiableAt 𝓘(ℝ, E5) 𝓘(ℝ, E4) (chartExtension p₀) (q : E5) :=
    (chartExtension_smooth_at p₀ q hq).contMDiffAt.mdifferentiableAt (by simp)
  have hi : MDifferentiableAt (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) q :=
    (contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt hq, heq,
    mfderiv_comp q hc hi, mfderiv_eq_fderiv]
  change fderiv ℝ (chartExtension p₀) (q : E5)
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) (q : E5)
      (mfderiv (𝓡 4) 𝓘(ℝ, E5) ((↑) : S4 → E5) q
        (KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection.tangentProjection q z))) = _
  have hp := KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection.projection_values.1 q z
  simpa [ContinuousLinearMap.comp_apply, ambientProjection_apply,
    KnotHolonomy.ProofExecution20261113.S4OutwardNativeOrientation.ambientColumn] using
    congrArg (fderiv ℝ (chartExtension p₀) (q : E5)) hp

run_cmd b162Boundary "PROJECTED_FIELD"


theorem projected_constant_field_smooth (z : E5) :
    ContMDiff (𝓡 4) (𝓡 4).tangent ∞
      (fun p : S4 => Bundle.TotalSpace.mk' E4 p
        (S4NativeProjectedConnection.tangentProjection p z)) := by
  intro p₀
  apply (contMDiffAt_section p₀).2
  have hp₀ : p₀ ∈ (chartAt E4 p₀).source := mem_chart_source E4 p₀
  have hc := chartExtension_smooth_at p₀ p₀ hp₀
  have hDC : ContMDiffAt (𝓡 4) 𝓘(ℝ, E5 →L[ℝ] E4) ∞
      (fun q : S4 => fderiv ℝ (chartExtension p₀) (q : E5)) p₀ := by
    exact (hc.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp p₀
      (contMDiff_coe_sphere (m := ∞)).contMDiffAt
  have hP : ContMDiffAt (𝓡 4) 𝓘(ℝ, E5) ∞
      (fun q : S4 => ambientProjection q z) p₀ :=
    ambientProjection_smooth.contMDiffAt.clm_apply contMDiffAt_const
  have h := hDC.clm_apply hP
  apply h.congr_of_eventuallyEq
  filter_upwards [(chartAt E4 p₀).open_source.mem_nhds hp₀] with q hq
  rw [← (trivializationAt E4 (TangentSpace (𝓡 4)) p₀).continuousLinearMapAt_apply_of_mem ℝ
    (by simpa using hq)]
  exact projection_in_chart p₀ q hq z

run_cmd b162Boundary "PROJECTED_FIELD_DONE"

open S4NativeProjectedConnection S4TwistedClifford S4TwistedCliffordSmooth S4TwistedCovariantDerivative
open S4TwistedDiracContraction S4TwistedDirac
attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

run_cmd b162Boundary "SMOOTH_SECTIONS"

theorem dirac_smooth_sections :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) →
∀ (σ : (q : S4) → TwistedPlus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (S4TwistedDirac.diracPlus E A σ p))) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
CovariantDerivative.ContMDiffCovariantDerivative A ∞ →
(∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p) →
∀ (σ : (q : S4) → TwistedMinus E q),
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) →
ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,TensorModel)) ∞ (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (S4TwistedDirac.diracMinus E A σ p))) := by
  constructor <;> intro E A
  ·
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    letI := (twisted_bundle_smooth E).1
    letI := (twisted_bundle_smooth E).2
    intro hA hC σ hσ
    have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) Set.univ := by
      simpa using hσ.contMDiffOn
    have hJet := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.1 E A hA hC σ hσOn)
    have hterm (a : Fin 5) :=
      (twisted_clifford_smooth_section_apply.1 E
        (fun p => tangentProjection p (EuclideanSpace.single a (1 : ℝ)))
        (fun p => tensorConnectionPlus E A σ p
          (tangentProjection p (EuclideanSpace.single a (1 : ℝ))))
        (projected_constant_field_smooth _) (hJet.clm_bundle_apply (projected_constant_field_smooth _)))
    have hsum := ContMDiff.sum_section (s := Finset.univ) (fun a _ => hterm a)
    have heq : (fun p : S4 => diracPlus E A σ p) =
        (fun p => ∑ a : Fin 5, twistedCliffordPlus E p
          (tangentProjection p (EuclideanSpace.single a (1 : ℝ)))
          (tensorConnectionPlus E A σ p
            (tangentProjection p (EuclideanSpace.single a (1 : ℝ))))) := by
      funext p
      rw [show diracPlus E A σ p = cliffordContractPlus E p (tensorConnectionPlus E A σ p) from rfl]
      exact congrFun (congrFun (congrFun (contraction_data_values.2.1) E) p) _
    simpa only [heq] using hsum
  ·
    letI := (plusRealPrebundle E).totalSpaceTopology
    letI := (minusRealPrebundle E).totalSpaceTopology
    letI := (plusRealPrebundle E).toFiberBundle
    letI := (minusRealPrebundle E).toFiberBundle
    letI := (plusRealPrebundle E).toVectorBundle
    letI := (minusRealPrebundle E).toVectorBundle
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
    letI := (twisted_bundle_smooth E).1
    letI := (twisted_bundle_smooth E).2
    intro hA hC σ hσ
    have hσOn : ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (∞ + 1)
        (fun p : S4 => Bundle.TotalSpace.mk' TensorModel p (σ p)) Set.univ := by
      simpa using hσ.contMDiffOn
    have hJet := contMDiffOn_univ.mp
      (S4TwistedCovariantDerivativeRegularity.tensor_connection_hom_smooth.2 E A hA hC σ hσOn)
    have hterm (a : Fin 5) :=
      (twisted_clifford_smooth_section_apply.2 E
        (fun p => tangentProjection p (EuclideanSpace.single a (1 : ℝ)))
        (fun p => tensorConnectionMinus E A σ p
          (tangentProjection p (EuclideanSpace.single a (1 : ℝ))))
        (projected_constant_field_smooth _) (hJet.clm_bundle_apply (projected_constant_field_smooth _)))
    have hsum := ContMDiff.sum_section (s := Finset.univ) (fun a _ => hterm a)
    have heq : (fun p : S4 => diracMinus E A σ p) =
        (fun p => ∑ a : Fin 5, twistedCliffordMinus E p
          (tangentProjection p (EuclideanSpace.single a (1 : ℝ)))
          (tensorConnectionMinus E A σ p
            (tangentProjection p (EuclideanSpace.single a (1 : ℝ))))) := by
      funext p
      rw [show diracMinus E A σ p = cliffordContractMinus E p (tensorConnectionMinus E A σ p) from rfl]
      exact congrFun (congrFun (congrFun (contraction_data_values.2.2) E) p) _
    simpa only [heq] using hsum

run_cmd b162Boundary "DATA_PLUS"

def diracSmoothPlus :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
(hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p),
ContMDiffSection (𝓡 4) TensorModel ∞ (TwistedPlus E) →ₗ[ℝ] ContMDiffSection (𝓡 4) TensorModel ∞ (TwistedMinus E) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC
  exact {
    toFun := fun σ => ⟨(fun p => diracPlus E A (fun q => σ q) p),
      dirac_smooth_sections.1 E A hA hC (fun q => σ q) σ.contMDiff⟩
    map_add' := by
      intro σ τ
      apply ContMDiffSection.ext
      intro p
      exact dirac_local_add.1 E A (fun q => σ q) (fun q => τ q) p σ.mdifferentiableAt τ.mdifferentiableAt
    map_smul' := by
      intro r σ
      apply ContMDiffSection.ext
      intro p
      change cliffordContractPlus E p (tensorConnectionPlus E A (r • (fun q => σ q)) p) =
        r • cliffordContractPlus E p (tensorConnectionPlus E A (fun q => σ q) p)
      rw [(tensorConnectionPlus E A).isCovariantDerivativeOnUniv.smul_const r σ.mdifferentiableAt (Set.mem_univ p)]
      exact (cliffordContractPlus E p).map_smul_of_tower r _
  }

run_cmd b162Boundary "PLUS_RECORD_DEF_DONE"

private theorem diracSmoothPlus_literal_record :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
(hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p),
diracSmoothPlus E A hA hC = {
    toFun := fun σ => ⟨(fun p => diracPlus E A (fun q => σ q) p),
      dirac_smooth_sections.1 E A hA hC (fun q => σ q) σ.contMDiff⟩
    map_add' := by
      intro σ τ
      apply ContMDiffSection.ext
      intro p
      exact dirac_local_add.1 E A (fun q => σ q) (fun q => τ q) p σ.mdifferentiableAt τ.mdifferentiableAt
    map_smul' := by
      intro r σ
      apply ContMDiffSection.ext
      intro p
      change cliffordContractPlus E p (tensorConnectionPlus E A (r • (fun q => σ q)) p) =
        r • cliffordContractPlus E p (tensorConnectionPlus E A (fun q => σ q) p)
      rw [(tensorConnectionPlus E A).isCovariantDerivativeOnUniv.smul_const r σ.mdifferentiableAt (Set.mem_univ p)]
      exact (cliffordContractPlus E p).map_smul_of_tower r _
  } := by
  intro E A hA hC
  rfl

run_cmd b162Boundary "DATA_MINUS"

def diracSmoothMinus :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
(hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p),
ContMDiffSection (𝓡 4) TensorModel ∞ (TwistedMinus E) →ₗ[ℝ] ContMDiffSection (𝓡 4) TensorModel ∞ (TwistedPlus E) := by
  intro E A
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  intro hA hC
  exact {
    toFun := fun σ => ⟨(fun p => diracMinus E A (fun q => σ q) p),
      dirac_smooth_sections.2 E A hA hC (fun q => σ q) σ.contMDiff⟩
    map_add' := by
      intro σ τ
      apply ContMDiffSection.ext
      intro p
      exact dirac_local_add.2 E A (fun q => σ q) (fun q => τ q) p σ.mdifferentiableAt τ.mdifferentiableAt
    map_smul' := by
      intro r σ
      apply ContMDiffSection.ext
      intro p
      change cliffordContractMinus E p (tensorConnectionMinus E A (r • (fun q => σ q)) p) =
        r • cliffordContractMinus E p (tensorConnectionMinus E A (fun q => σ q) p)
      rw [(tensorConnectionMinus E A).isCovariantDerivativeOnUniv.smul_const r σ.mdifferentiableAt (Set.mem_univ p)]
      exact (cliffordContractMinus E p).map_smul_of_tower r _
  }

run_cmd b162Boundary "MINUS_RECORD_DEF_DONE"

private theorem diracSmoothMinus_literal_record :
∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
(hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p),
diracSmoothMinus E A hA hC = {
    toFun := fun σ => ⟨(fun p => diracMinus E A (fun q => σ q) p),
      dirac_smooth_sections.2 E A hA hC (fun q => σ q) σ.contMDiff⟩
    map_add' := by
      intro σ τ
      apply ContMDiffSection.ext
      intro p
      exact dirac_local_add.2 E A (fun q => σ q) (fun q => τ q) p σ.mdifferentiableAt τ.mdifferentiableAt
    map_smul' := by
      intro r σ
      apply ContMDiffSection.ext
      intro p
      change cliffordContractMinus E p (tensorConnectionMinus E A (r • (fun q => σ q)) p) =
        r • cliffordContractMinus E p (tensorConnectionMinus E A (fun q => σ q) p)
      rw [(tensorConnectionMinus E A).isCovariantDerivativeOnUniv.smul_const r σ.mdifferentiableAt (Set.mem_univ p)]
      exact (cliffordContractMinus E p).map_smul_of_tower r _
  } := by
  intro E A hA hC
  rfl

run_cmd b162Boundary "DATA_VALUES"


theorem dirac_smooth_data_values :
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
(hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p),
(fun (σ : ContMDiffSection (𝓡 4) TensorModel ∞ (TwistedPlus E)) (p : S4) => diracSmoothPlus E A hA hC σ p) =
(fun (σ : ContMDiffSection (𝓡 4) TensorModel ∞ (TwistedPlus E)) (p : S4) => S4TwistedDirac.diracPlus E A (fun q => σ q) p)) ∧
(∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (A : CovariantDerivative (𝓡 4) ASDSectors.SU2Model E.Fiber),
letI := (plusRealPrebundle E).totalSpaceTopology;
letI := (minusRealPrebundle E).totalSpaceTopology;
letI := (plusRealPrebundle E).toFiberBundle;
letI := (minusRealPrebundle E).toFiberBundle;
letI := (plusRealPrebundle E).toVectorBundle;
letI := (minusRealPrebundle E).toVectorBundle;
letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
∀ (hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞)
(hC : ∀ (f : S4 → ℂ) (t : (q : S4) → E.Fiber q),
 ContMDiff (𝓡 4) 𝓘(ℝ,ℂ) ∞ f →
 ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,ASDSectors.SU2Model)) ∞ (fun q => Bundle.TotalSpace.mk' ASDSectors.SU2Model q (t q)) →
 ∀ (p:S4) (u:TangentSpace (𝓡 4) p),
 A (fun q=>f q • t q) p u = f p • A t p u + (mvfderiv (𝓡 4) f p u) • t p),
(fun (σ : ContMDiffSection (𝓡 4) TensorModel ∞ (TwistedMinus E)) (p : S4) => diracSmoothMinus E A hA hC σ p) =
(fun (σ : ContMDiffSection (𝓡 4) TensorModel ∞ (TwistedMinus E)) (p : S4) => S4TwistedDirac.diracMinus E A (fun q => σ q) p)) := by
  constructor <;> intro E A hA hC <;> rfl

end KnotHolonomy.ProofExecution20261113.S4TwistedDiracSmooth

run_cmd b162Boundary "SOURCE_EOF"


-- Restore the original proof-local dictionaries for the appended exact contract applications.
attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.h4Inner
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusReal
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusTower
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusComm'
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusBounded
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.plusConstContinuous
  KnotHolonomy.ProofExecution20261113.S4TwistedDiracContraction.minusConstContinuous

run_cmd b162Boundary "EXPECTED_DICTIONARIES_READY"
