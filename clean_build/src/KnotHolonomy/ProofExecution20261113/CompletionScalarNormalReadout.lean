import KnotHolonomy.ProofExecution20261113.CompletionMetricCompatibleNormalConnection
import KnotHolonomy.ProofExecution20261113.CompletionOrientedNormalFrameCore
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

open Set Function Filter Bundle Manifold Module Topology
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff Manifold BigOperators Matrix

namespace KnotHolonomy.ProofExecution20261113.CompletionScalarNormalReadout

noncomputable def scalarConnection :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (a p : Completion.Surface d), TangentSpace (𝓡 2) p →L[ℝ] ℝ :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
fun a p =>
  (CompletionRelativeNormalMetric.relativeInnerCLM d p (CompletionOrientedNormalFrame.orientedNormalFrame d a 1 p)).comp
    (CompletionMetricCompatibleNormalConnection.metricNormalConnection d (CompletionOrientedNormalFrame.orientedNormalFrame d a 0) p)

private theorem scalarConnection_whole_value :
  @scalarConnection = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
fun a p =>
  (CompletionRelativeNormalMetric.relativeInnerCLM d p (CompletionOrientedNormalFrame.orientedNormalFrame d a 1 p)).comp
    (CompletionMetricCompatibleNormalConnection.metricNormalConnection d (CompletionOrientedNormalFrame.orientedNormalFrame d a 0) p)) := rfl

noncomputable def chartConnection :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
Completion.Surface d → Model 2 → Model 2 →L[ℝ] ℝ :=
fun {K} d =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
fun a x =>
  ((scalarConnection d a ((CompletionOrientedNormalFrame.surfaceChart d a) x)).comp
    (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) (CompletionOrientedNormalFrame.surfaceChart d a) x)).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap

private theorem chartConnection_whole_value :
  @chartConnection = (fun (K : Representative) (d : ImmersedDisk K) =>
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
fun a x =>
  ((scalarConnection d a ((CompletionOrientedNormalFrame.surfaceChart d a) x)).comp
    (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) (CompletionOrientedNormalFrame.surfaceChart d a) x)).comp
    (NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm.toContinuousLinearMap) := rfl

theorem scalarConnection_apply :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (a p : Completion.Surface d) (X : TangentSpace (𝓡 2) p),
scalarConnection d a p X = CompletionRelativeNormalMetric.relativeInnerCLM d p
  (CompletionOrientedNormalFrame.orientedNormalFrame d a 1 p)
  (CompletionMetricCompatibleNormalConnection.metricNormalConnection d (CompletionOrientedNormalFrame.orientedNormalFrame d a 0) p X) := by
  intros
  rfl

theorem chartConnection_apply :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (a : Completion.Surface d) (x v : Model 2),
chartConnection d a x v = scalarConnection d a ((CompletionOrientedNormalFrame.surfaceChart d a) x)
  (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) (CompletionOrientedNormalFrame.surfaceChart d a) x
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) x).symm v)) := by
  intros
  rfl

private noncomputable def finiteColumns (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : (Fin 2 → W) ≃L[ℝ] (Model 2 →L[ℝ] W) :=
  (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).trans
    (LinearMap.toContinuousLinearMap :
      (Model 2 →ₗ[ℝ] W) ≃ₗ[ℝ] (Model 2 →L[ℝ] W))).toContinuousLinearEquiv

private theorem finiteColumns_reconstruct {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (A : Model 2 →L[ℝ] W) :
    finiteColumns W (fun i => A ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i)) = A := by
  apply ContinuousLinearMap.ext
  intro v
  change ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).symm A.toLinearMap)) v = A v
  exact congrArg (fun f : Model 2 →ₗ[ℝ] W => f v)
    (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ).apply_symm_apply A.toLinearMap)

private theorem expansion_of_orthonormal_span {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (h : E →L[ℝ] E →L[ℝ] ℝ) (F : Fin 2 → E)
    (horth : ∀ i j : Fin 2, h (F i) (F j) = if i = j then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range F) = ⊤) (q : E) :
    q = (h (F 0) q) • F 0 + (h (F 1) q) • F 1 := by
  have hq : q ∈ Submodule.span ℝ (Set.range F) := by rw [hspan]; trivial
  induction hq using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      fin_cases i <;> simp [horth]
  | zero => simp
  | add u v hu hv ihu ihv =>
      calc
        u + v = ((h (F 0) u) • F 0 + (h (F 1) u) • F 1) +
            ((h (F 0) v) • F 0 + (h (F 1) v) • F 1) := congrArg₂ (· + ·) ihu ihv
        _ = (h (F 0) (u + v)) • F 0 + (h (F 1) (u + v)) • F 1 := by
          simp only [map_add, add_smul]
          abel
  | smul r u hu ihu =>
      calc
        r • u = r • ((h (F 0) u) • F 0 + (h (F 1) u) • F 1) := congrArg (fun x => r • x) ihu
        _ = (h (F 0) (r • u)) • F 0 + (h (F 1) (r • u)) • F 1 := by
          simp only [map_smul, ContinuousLinearMap.smul_apply, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]

private theorem mvfderiv_zero_of_locally_constant :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
∀ (p : Completion.Surface d) (f : Completion.Surface d → ℝ) (c : ℝ),
  f =ᶠ[𝓝 p] (fun _ => c) → mvfderiv (𝓡 2) f p = 0 := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  dsimp only
  intro p f c hf
  have hd := hf.mfderiv_eq (I := 𝓡 2) (I' := 𝓘(ℝ, ℝ))
  simp only [mfderiv_const, ContinuousLinearMap.comp_zero] at hd
  simp [mvfderiv, hd]

private theorem covariant_smoothOn_of_local_section :
  ∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (U : Set (Completion.Surface d)) (σ : ∀ p : Completion.Surface d, Q p),
  IsOpen U →
  ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
    (fun p => Bundle.TotalSpace.mk' (Model 2) p (σ p)) U →
  ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2 →L[ℝ] Model 2)) ∞
    (fun p => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2) p
      (CompletionMetricCompatibleNormalConnection.metricNormalConnection d σ p)) U := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro U σ hU hσ p hp
  obtain ⟨f, _, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) p).mem_iff.mp
    (hU.mem_nhds hp)
  let τ := fun q => (f q : ℝ) • σ q
  have hτ : ContMDiff (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun q => Bundle.TotalSpace.mk' (Model 2) q (τ q)) := by
    exact f.contMDiff.contMDiffOn.smul_section_of_tsupport hU hf hσ
  have hcov := (CompletionMetricCompatibleNormalConnection.metricNormalConnection_smooth d).contMDiff.contMDiff
    (σ := τ) (by simpa using hτ.contMDiffOn)
  have hone : {q : Completion.Surface d | f q = 1} ∈ 𝓝 p := f.eventuallyEq_one
  have hinterior : p ∈ interior {q : Completion.Surface d | f q = 1} := mem_interior_iff_mem_nhds.mpr hone
  have heq : ∀ᶠ q in 𝓝 p,
      CompletionMetricCompatibleNormalConnection.metricNormalConnection d τ q =
      CompletionMetricCompatibleNormalConnection.metricNormalConnection d σ q := by
    filter_upwards [hU.mem_nhds hp, isOpen_interior.mem_nhds hinterior] with q hqU hqone
    have hloc : ∀ᶠ y in 𝓝 q, τ y = σ y := by
      filter_upwards [isOpen_interior.mem_nhds hqone] with y hy
      have hyone : f y = 1 := (interior_subset : interior {q : Completion.Surface d | f q = 1} ⊆ {q | f q = 1}) hy
      simp [τ, hyone]
    have hσq := (hσ q hqU).contMDiffAt (hU.mem_nhds hqU)
    exact (CompletionMetricCompatibleNormalConnection.metricNormalConnection d).isCovariantDerivativeOn.congr_of_eventuallyEq
      (hτ.contMDiffAt.mdifferentiableAt (by simp)) (hσq.mdifferentiableAt (by simp))
      (hU.mem_nhds hqU) hloc
  exact (hcov p (Set.mem_univ p)).contMDiffAt (Filter.univ_mem) |>.congr_of_eventuallyEq
    (heq.mono fun q hq => congrArg (fun w => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2) q w) hq.symm) |>.contMDiffWithinAt

theorem scalarConnection_smoothOn :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ a : Completion.Surface d,
ContMDiffOn (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2 →L[ℝ] ℝ)) ∞
  (fun p => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] ℝ) p (scalarConnection d a p))
  (CompletionNormalQuotientLocalFactory.localBaseSet d a) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro a
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d a
  let F := CompletionOrientedNormalFrame.orientedNormalFrame d a
  have hU : IsOpen U := CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a
  have hF := (CompletionOrientedNormalFrame.orientedNormalFrame_spec d a).1
  have hnabla := covariant_smoothOn_of_local_section d U (F 0) hU (hF 0)
  intro p hp
  let T : Completion.Surface d → Type := TangentSpace (𝓡 2)
  let eT := trivializationAt (Model 2) T p
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  let C := fun q : Completion.Surface d => ContinuousLinearMap.inCoordinates
    (Model 2) T ℝ (Bundle.Trivial (Completion.Surface d) ℝ)
    p q p q (scalarConnection d a q)
  have hpT : p ∈ eT.baseSet := mem_baseSet_trivializationAt _ _ p
  have hF1 := ((hF 1) p hp).contMDiffAt (hU.mem_nhds hp)
  have hnabla0 := (hnabla p hp).contMDiffAt (hU.mem_nhds hp)
  have hh := (CompletionRelativeNormalMetric.relativeInnerCLM_smooth d).contMDiffAt (x := p)
  have hX (i : Fin 2) : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
      (fun q => Bundle.TotalSpace.mk' (Model 2) q (eT.symmL ℝ q (B i))) p := by
    have hm : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2 →L[ℝ] Model 2)) ∞
        (fun q => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] Model 2) q (eT.symmL ℝ q)) p :=
      eT.contMDiffAt_symmL hpT
    have hc : ContMDiffAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
        (fun q => Bundle.TotalSpace.mk' (Model 2)
          (E := fun _ : Completion.Surface d => Model 2) q (B i)) p := by
      rw [Bundle.contMDiffAt_section]
      exact contMDiffAt_const
    exact hm.clm_bundle_apply hc
  have hcoeff (i : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞
      (fun q => scalarConnection d a q (eT.symmL ℝ q (B i))) p := by
    have hval := hnabla0.clm_bundle_apply (hX i)
    have hpair := hh.clm_bundle_apply₂ hF1 hval
    rw [Bundle.contMDiffAt_section] at hpair
    simpa [scalarConnection, F] using hpair
  have hCcoeff (i : Fin 2) : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun q => C q (B i)) p := by
    apply (hcoeff i).congr_of_eventuallyEq
    filter_upwards [eT.open_baseSet.mem_nhds hpT] with q hq
    simp [C, ContinuousLinearMap.inCoordinates, hom_trivializationAt,
      Bundle.Trivialization.continuousLinearMap_apply, Trivialization.linearMapAt_apply,
      eT, hq]
  have hC : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 →L[ℝ] ℝ) ∞ C p := by
    have hcols : ContMDiffAt (𝓡 2) 𝓘(ℝ,Model 2 →L[ℝ] ℝ) ∞
        (fun q => finiteColumns ℝ (fun i => C q (B i))) p :=
      (finiteColumns ℝ).toContinuousLinearMap.contDiff.comp_contMDiffAt
        (contMDiffAt_pi_space.mpr fun i => hCcoeff i)
    simpa only [B, finiteColumns_reconstruct] using hcols
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_hom_bundle]
  exact ⟨contMDiffAt_id, hC⟩

theorem scalarConnection_frame_derivatives :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (a p : Completion.Surface d), p ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a →
∀ X : TangentSpace (𝓡 2) p,
(CompletionMetricCompatibleNormalConnection.metricNormalConnection d (CompletionOrientedNormalFrame.orientedNormalFrame d a 0) p X =
  (scalarConnection d a p X) • CompletionOrientedNormalFrame.orientedNormalFrame d a 1 p) ∧
(CompletionMetricCompatibleNormalConnection.metricNormalConnection d (CompletionOrientedNormalFrame.orientedNormalFrame d a 1) p X =
  (-(scalarConnection d a p X)) • CompletionOrientedNormalFrame.orientedNormalFrame d a 0 p) := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro a p hp X
  letI : IsClosed (CompletionNormalQuotientTransport.completedTangentImage d p :
      Set (TangentSpace (𝓡 4) (Completion.surfaceMap d p))) :=
    (CompletionNormalQuotientTransport.completedTangentImage d p).closed_of_finiteDimensional
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d a
  let F := CompletionOrientedNormalFrame.orientedNormalFrame d a
  let h := CompletionRelativeNormalMetric.relativeInnerCLM d p
  let nabla := CompletionMetricCompatibleNormalConnection.metricNormalConnection d
  have hU : IsOpen U := CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a
  have hspec := CompletionOrientedNormalFrame.orientedNormalFrame_spec d a
  have hspan : Submodule.span ℝ (Set.range (fun i : Fin 2 => F i p)) = ⊤ :=
    (hspec.2.2 p hp).1
  have horth : ∀ i j : Fin 2, h (F i p) (F j p) = if i = j then 1 else 0 :=
    (hspec.2.2 p hp).2.1
  have hsymm (u v : CompletionNormalQuotientTransport.CompletedNormalFiber d p) : h u v = h v u := by
    change CompletionRelativeNormalMetric.relativeInner d p u v = CompletionRelativeNormalMetric.relativeInner d p v u
    exact CompletionRelativeNormalMetric.relativeInner_symmetric d p u v
  have hdiff (i : Fin 2) : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun q => Bundle.TotalSpace.mk' (Model 2) q (F i q)) p :=
    (((hspec.1 i) p hp).contMDiffAt (hU.mem_nhds hp)).mdifferentiableAt (by simp)
  have hzero (i j : Fin 2) : mvfderiv (𝓡 2)
      (fun q => CompletionRelativeNormalMetric.relativeInnerCLM d q (F i q) (F j q)) p = 0 := by
    apply mvfderiv_zero_of_locally_constant d p _ (if i = j then 1 else 0)
    filter_upwards [hU.mem_nhds hp] with q hq
    exact (hspec.2.2 q hq).2.1 i j
  have hcompat (i j : Fin 2) :
      h (nabla (F i) p X) (F j p) + h (F i p) (nabla (F j) p X) = 0 := by
    have hc := CompletionMetricCompatibleNormalConnection.metricNormalConnection_compatible d p
      (F i) (F j) (hdiff i) (hdiff j) X
    change mvfderiv (𝓡 2) (fun q => CompletionRelativeNormalMetric.relativeInnerCLM d q
      (F i q) (F j q)) p X = h (nabla (F i) p X) (F j p) + h (F i p) (nabla (F j) p X) at hc
    rw [hzero i j] at hc
    simpa using hc.symm
  have h00 : h (F 0 p) (nabla (F 0) p X) = 0 := by
    have hc := hcompat 0 0
    rw [hsymm (nabla (F 0) p X) (F 0 p)] at hc
    linarith
  have h11 : h (F 1 p) (nabla (F 1) p X) = 0 := by
    have hc := hcompat 1 1
    rw [hsymm (nabla (F 1) p X) (F 1 p)] at hc
    linarith
  have h01 : h (F 0 p) (nabla (F 1) p X) = - h (F 1 p) (nabla (F 0) p X) := by
    have hc := hcompat 0 1
    rw [hsymm (nabla (F 0) p X) (F 1 p)] at hc
    linarith
  constructor
  · have he := expansion_of_orthonormal_span h (fun i => F i p) horth hspan (nabla (F 0) p X)
    simpa [h00, scalarConnection, h, F, nabla] using he
  · have he := expansion_of_orthonormal_span h (fun i => F i p) horth hspan (nabla (F 1) p X)
    simpa [h11, h01, scalarConnection, h, F, nabla] using he

theorem chartConnection_smoothOn :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ a : Completion.Surface d,
ContDiffOn ℝ ∞ (chartConnection d a) (CompletionOrientedNormalFrame.surfaceChart d a).source := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  dsimp only
  intro a
  let χ := CompletionOrientedNormalFrame.surfaceChart d a
  let S := χ.source
  let U := CompletionNormalQuotientLocalFactory.localBaseSet d a
  let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hS : IsOpen S := χ.open_source
  have hU : IsOpen U := CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a
  have hchart := CompletionOrientedNormalFrame.surfaceChart_spec d a
  have hχ : ContMDiffOn 𝓘(ℝ,Model 2) (𝓡 2) ∞ χ S := hchart.2.2.1
  have hmap := hχ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hS.uniqueMDiffOn
  rw [← contMDiffOn_iff_contDiffOn]
  intro x hx
  have hxU : χ x ∈ U := by
    change χ x ∈ CompletionNormalQuotientLocalFactory.localBaseSet d a
    rw [← hchart.1]
    exact χ.map_source hx
  have hχx := (hχ x hx).contMDiffAt (hS.mem_nhds hx)
  have hA := ((scalarConnection_smoothOn d a) (χ x) hxU).contMDiffAt (hU.mem_nhds hxU)
  have hAχ := hA.comp x hχx
  have hcol (i : Fin 2) : ContMDiffAt 𝓘(ℝ,Model 2) 𝓘(ℝ,ℝ) ∞
      (fun y => chartConnection d a y (B i)) x := by
    let J := fun y : Model 2 => (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (B i)
    have hJ : ContMDiff 𝓘(ℝ,Model 2) (𝓘(ℝ,Model 2).prod 𝓘(ℝ,Model 2)) ∞
        (fun y => Bundle.TotalSpace.mk' (Model 2) y (J y)) := by
      intro y
      rw [Bundle.contMDiffAt_section]
      have hj (z : Model 2) : (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (B i) = B i := rfl
      simpa [J, hj] using (contMDiffAt_const :
        ContMDiffAt 𝓘(ℝ,Model 2) 𝓘(ℝ,Model 2) ∞ (fun _ : Model 2 => B i) y)
    have hmapJ := hmap.comp hJ.contMDiffOn (by intro y hy; exact hy)
    have hmapAt := (hmapJ x hx).contMDiffAt (hS.mem_nhds hx)
    have hX : ContMDiffAt 𝓘(ℝ,Model 2) ((𝓡 2).prod 𝓘(ℝ,Model 2)) ∞
        (fun y => Bundle.TotalSpace.mk' (Model 2) (χ y)
          (mfderiv 𝓘(ℝ,Model 2) (𝓡 2) χ y (J y))) x := by
      apply hmapAt.congr_of_eventuallyEq
      filter_upwards [hS.mem_nhds hx] with y hy
      simp [tangentMapWithin, mfderivWithin_of_mem_nhds (hS.mem_nhds hy), J]
    change ContMDiffAt 𝓘(ℝ,Model 2) ((𝓡 2).prod 𝓘(ℝ,Model 2 →L[ℝ] ℝ)) ∞
      (fun y => Bundle.TotalSpace.mk' (Model 2 →L[ℝ] ℝ)
        (E := fun q : Completion.Surface d => TangentSpace (𝓡 2) q →L[ℝ] ℝ)
        (χ y) (scalarConnection d a (χ y))) x at hAχ
    have hpair := hAχ.clm_bundle_apply (F₂ := ℝ) (E₂ := Bundle.Trivial (Completion.Surface d) ℝ) hX
    rw [contMDiffAt_totalSpace] at hpair
    simpa [chartConnection_apply, χ, J] using hpair.2
  have hfull : ContMDiffAt 𝓘(ℝ,Model 2) 𝓘(ℝ,Model 2 →L[ℝ] ℝ) ∞
      (chartConnection d a) x := by
    have hcols : ContMDiffAt 𝓘(ℝ,Model 2) 𝓘(ℝ,Model 2 →L[ℝ] ℝ) ∞
        (fun y => finiteColumns ℝ (fun i => chartConnection d a y (B i))) x :=
      (finiteColumns ℝ).toContinuousLinearMap.contDiff.comp_contMDiffAt
        (contMDiffAt_pi_space.mpr fun i => hcol i)
    simpa only [B, finiteColumns_reconstruct] using hcols
  exact hfull.contMDiffWithinAt

theorem scalarConnection_overlap :
∀ {K : Representative} (d : ImmersedDisk K),
let G := CompletionGeometryAssembly.geometryData d;
letI := G.ambientCharts; letI := G.ambientManifold;
letI := G.surfaceCharts; letI := G.surfaceManifold;
let Q := CompletionNormalQuotientTransport.CompletedNormalFiber d;
letI := G.surfaceT2; letI := G.surfaceSecondCountable;
letI := CompletionNormalFiberBundle.normalFiberBundle d;
letI := CompletionNormalVectorBundle.normalVectorBundle d;
∀ (a b p : Completion.Surface d),
p ∈ (CompletionNormalQuotientLocalFactory.localBaseSet d a ∩ CompletionNormalQuotientLocalFactory.localBaseSet d b) →
let c : Completion.Surface d → ℝ := fun q => CompletionOrientedNormalFrame.frameTransition d a b q 0 0;
let r : Completion.Surface d → ℝ := fun q => CompletionOrientedNormalFrame.frameTransition d a b q 1 0;
∀ X : TangentSpace (𝓡 2) p,
scalarConnection d b p X = scalarConnection d a p X +
  c p * mvfderiv (𝓡 2) r p X - r p * mvfderiv (𝓡 2) c p X := by
  intro K d
  let G := CompletionGeometryAssembly.geometryData d
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := G.surfaceCharts; letI := G.surfaceManifold
  letI := G.surfaceT2; letI := G.surfaceSecondCountable
  letI := CompletionNormalFiberBundle.normalFiberBundle d
  letI := CompletionNormalVectorBundle.normalVectorBundle d
  letI := CompletionRelativeNormalConnection.normalSmoothBundle d
  dsimp only
  intro a b p hp
  let W := CompletionNormalQuotientLocalFactory.localBaseSet d a ∩
    CompletionNormalQuotientLocalFactory.localBaseSet d b
  let Fa := CompletionOrientedNormalFrame.orientedNormalFrame d a
  let Fb := CompletionOrientedNormalFrame.orientedNormalFrame d b
  let c : Completion.Surface d → ℝ := fun q => CompletionOrientedNormalFrame.frameTransition d a b q 0 0
  let r : Completion.Surface d → ℝ := fun q => CompletionOrientedNormalFrame.frameTransition d a b q 1 0
  let nabla := CompletionMetricCompatibleNormalConnection.metricNormalConnection d
  let h := CompletionRelativeNormalMetric.relativeInnerCLM d p
  have hW : IsOpen W := (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).inter
    (CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b)
  have hs := CompletionOrientedNormalFrame.frameTransition_spec d a b
  have hfa := (CompletionOrientedNormalFrame.orientedNormalFrame_spec d a).1
  have hfb := (CompletionOrientedNormalFrame.orientedNormalFrame_spec d b).1
  have hdc : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) c p :=
    ((hs.1 0 0 p hp).contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  have hdr : MDifferentiableAt (𝓡 2) 𝓘(ℝ,ℝ) r p :=
    ((hs.1 1 0 p hp).contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp)
  have hdfa (i : Fin 2) : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun q => Bundle.TotalSpace.mk' (Model 2) q (Fa i q)) p :=
    ((hfa i p hp.1).contMDiffAt
      ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d a).mem_nhds hp.1)).mdifferentiableAt (by simp)
  have hdfb : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun q => Bundle.TotalSpace.mk' (Model 2) q (Fb 0 q)) p :=
    ((hfb 0 p hp.2).contMDiffAt
      ((CompletionNormalQuotientLocalFactory.localBaseSet_isOpen d b).mem_nhds hp.2)).mdifferentiableAt (by simp)
  have hdcsec : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun q => Bundle.TotalSpace.mk' (Model 2) q (c q • Fa 0 q)) p := by
    exact hdc.smul_section (hdfa 0)
  have hdrsec : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun q => Bundle.TotalSpace.mk' (Model 2) q (r q • Fa 1 q)) p := by
    exact hdr.smul_section (hdfa 1)
  have hsum : MDifferentiableAt (𝓡 2) ((𝓡 2).prod 𝓘(ℝ,Model 2))
      (fun q => Bundle.TotalSpace.mk' (Model 2) q (c q • Fa 0 q + r q • Fa 1 q)) p :=
    mdifferentiableAt_add_section hdcsec hdrsec
  have hF0 : ∀ᶠ q in 𝓝 p, Fb 0 q = c q • Fa 0 q + r q • Fa 1 q := by
    filter_upwards [hW.mem_nhds hp] with q hq
    have ht := (hs.2 q hq).2.2.1 0
    simpa [Fa, Fb, c, r, Fin.sum_univ_two, add_comm] using ht
  have hframe1 : Fb 1 p = (-r p) • Fa 0 p + c p • Fa 1 p := by
    have ht := (hs.2 p hp).2.2.1 1
    have hm := (hs.2 p hp).2.2.2.1
    have hm01 : CompletionOrientedNormalFrame.frameTransition d a b p 0 1 = -r p := by
      rw [hm]; rfl
    have hm11 : CompletionOrientedNormalFrame.frameTransition d a b p 1 1 = c p := by
      rw [hm]; rfl
    simpa [Fa, Fb, c, r, Fin.sum_univ_two, hm01, hm11, add_comm] using ht
  have hcr : c p ^ 2 + r p ^ 2 = 1 := (hs.2 p hp).2.2.2.2
  have hcong : nabla (Fb 0) p = nabla (fun q => c q • Fa 0 q + r q • Fa 1 q) p :=
    nabla.isCovariantDerivativeOn.congr_of_eventuallyEq hdfb hsum (hW.mem_nhds hp) hF0
  have hadd := nabla.isCovariantDerivativeOn.add hdcsec hdrsec
  have hleib0 := nabla.isCovariantDerivativeOn.leibniz (hdfa 0) hdc
  have hleib1 := nabla.isCovariantDerivativeOn.leibniz (hdfa 1) hdr
  change nabla (fun q => c q • Fa 0 q) p = _ at hleib0
  change nabla (fun q => r q • Fa 1 q) p = _ at hleib1
  have hderiv := scalarConnection_frame_derivatives d a p hp.1
  have horth := (CompletionOrientedNormalFrame.orientedNormalFrame_spec d a).2.2 p hp.1 |>.2.1
  have horth' : ∀ i j : Fin 2, h (Fa i p) (Fa j p) = if i = j then 1 else 0 := horth
  intro X
  have hD : nabla (Fb 0) p X =
      (mvfderiv (𝓡 2) c p X - r p * scalarConnection d a p X) • Fa 0 p +
      (mvfderiv (𝓡 2) r p X + c p * scalarConnection d a p X) • Fa 1 p := by
    rw [hcong]
    change nabla ((fun q => c q • Fa 0 q) + (fun q => r q • Fa 1 q)) p X = _
    rw [hadd, hleib0, hleib1]
    have hderiv0 : nabla (Fa 0) p X = scalarConnection d a p X • Fa 1 p := (hderiv X).1
    have hderiv1 : nabla (Fa 1) p X = (-(scalarConnection d a p X)) • Fa 0 p := (hderiv X).2
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hderiv0, hderiv1, smul_add, add_smul, sub_smul, smul_smul]
    all_goals module
  rw [scalarConnection_apply]
  change h (Fb 1 p) (nabla (Fb 0) p X) =
    scalarConnection d a p X + c p * mvfderiv (𝓡 2) r p X - r p * mvfderiv (𝓡 2) c p X
  rw [hframe1, hD]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    RingHom.id_apply, smul_eq_mul, horth', if_pos, if_neg, Fin.isValue]
  norm_num
  have hcra := congrArg (fun z : ℝ => z * scalarConnection d a p X) hcr
  nlinarith [hcra]

end KnotHolonomy.ProofExecution20261113.CompletionScalarNormalReadout
