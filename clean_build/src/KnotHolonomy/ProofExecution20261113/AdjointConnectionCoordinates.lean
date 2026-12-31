import KnotHolonomy.ProofExecution20261113.AdjointConnectionLocalRegularity
import KnotHolonomy.FullContracts20261013.CovariantSobolev
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113
open scoped BigOperators Topology ContDiff Manifold Bundle
run_cmd do let err ← IO.getStderr; err.putStrLn "B41:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointConnectionCoordinates
universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

def fiberFrame (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ}, ASDGeometry.Complement G → OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel → Fin r → ASDAdjoint.Section E := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrame bF.toBasis

run_cmd do let err ← IO.getStderr; err.putStrLn "B41:FRAME:NOT_PASS"; err.flush

def sectionComponent (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ {r : ℕ}, ASDGeometry.Complement G → OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel →
      ASDAdjoint.Section E →ₗ[ℝ] (Fin r → ASDGeometry.Complement G → ℝ) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF
  exact { toFun := fun σ i q => (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) bF.toBasis i q (σ q)
          map_add' := by intros; ext i q; simp
          map_smul' := by intros; ext i q; simp }

run_cmd do let err ← IO.getStderr; err.putStrLn "B41:COMPONENT:NOT_PASS"; err.flush

def connectionCoefficient (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    ∀ (A : E.NativeConnection), ASDAdjoint.NativeAdjointConnection E J A →
      ∀ {r : ℕ}, ASDGeometry.Complement G → OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel →
      Fin r → Fin r → (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q → ℝ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro A D r a bF i j q v
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) bF.toBasis i q (D.val (fiberFrame E J a bF j) q v)

theorem fiberFrame_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel), fiberFrame E J a bF = (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrame bF.toBasis := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF
  rfl

theorem sectionComponent_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel), ⇑(sectionComponent E J a bF) = (fun (σ : ASDAdjoint.Section E) (i : Fin r) (q : ASDGeometry.Complement G) => (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) bF.toBasis i q (σ q)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF
  rfl

theorem sectionComponent_eq_inner :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel), ∀ (q : ASDGeometry.Complement G), q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet → ∀ (σ : ASDAdjoint.Section E) (i : Fin r), sectionComponent E J a bF σ i q = inner ℝ ((trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt ℝ q (σ q)) (bF i) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF q hq σ i
  change (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) bF.toBasis i q (σ q) = _
  rw [(trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff_eq_coeff (I := 𝓡 4) (b := bF.toBasis) (s := σ) hq]
  rw [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, real_inner_comm]
  rw [(trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).continuousLinearMapAt_apply_of_mem ℝ hq (σ q)]

theorem fiberFrame_contMDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel), ∀ (i : Fin r), ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞ (fun q => (⟨q, fiberFrame E J a bF i q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF i
  exact (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).contMDiffOn_localFrame_baseSet ∞ bF.toBasis i

theorem sectionComponent_contMDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel), ∀ (U : Set (ASDGeometry.Complement G)), IsOpen U → U ⊆ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet → ∀ (σ : ASDAdjoint.Section E), ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) ∞ (fun q => (⟨q, σ q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) U → ∀ (i : Fin r), ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ (sectionComponent E J a bF σ i) U := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF U hU hsub σ hσ i
  exact contMDiffOn_localFrameCoeff bF.toBasis hU hsub hσ i

theorem connectionCoefficient_full_value :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel), ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A), connectionCoefficient E J A D a bF = (fun (i j : Fin r) (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q) => (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) bF.toBasis i q (D.val (fiberFrame E J a bF j) q v)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF A D
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B41:FORMULA:NOT_PASS"; err.flush

theorem connection_coordinate_formula :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel), ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (q : ASDGeometry.Complement G), q ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet → ∀ (σ : ASDAdjoint.Section E), MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel)) (fun q => (⟨q, σ q⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q → ∀ (v : TangentSpace (𝓡 4) q) (i : Fin r), (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).localFrameCoeff (𝓡 4) bF.toBasis i q (D.val σ q v) = mvfderiv (𝓡 4) (sectionComponent E J a bF σ i) q v + ∑ j : Fin r, connectionCoefficient E J A D a bF i j q v * sectionComponent E J a bF σ j q := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF A D q hq σ hσ v i
  classical
  let e := trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a
  let f : Fin r → ASDGeometry.Complement G → ℝ := fun j => sectionComponent E J a bF σ j
  let s : Fin r → ASDAdjoint.Section E := fun j => fiberFrame E J a bF j
  have hf (j : Fin r) : MDifferentiableAt (𝓡 4) 𝓘(ℝ) (f j) q := by
    exact mdifferentiableAt_localFrameCoeff bF.toBasis hq hσ j
  have hs (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, s j x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
    exact ((fiberFrame_contMDiffOn E J a bF j q hq).contMDiffAt
      (e.open_baseSet.mem_nhds hq)).mdifferentiableAt (by simp)
  have hterm (j : Fin r) : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, (f j • s j) x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q :=
    (hf j).smul_section (hs j)
  have hsum (t : Finset (Fin r)) :
      D.val (∑ j ∈ t, f j • s j) q = ∑ j ∈ t, D.val (f j • s j) q := by
    induction t using Finset.induction_on with
    | empty => simp [D.val.isCovariantDerivativeOnUniv.zero]
    | @insert j t hj ih =>
      have ht : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
          (fun x => (⟨x, (∑ k ∈ t, f k • s k) x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
        simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := t) (fun k hk => hterm k))
      rw [Finset.sum_insert hj, Finset.sum_insert hj,
        D.val.isCovariantDerivativeOnUniv.add (hterm j) ht, ih]
  have hsumdiff : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDAdjoint.AdjointModel))
      (fun x => (⟨x, (∑ j : Fin r, f j • s j) x⟩ : TotalSpace ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E))) q := by
    simpa only [Finset.sum_apply] using (MDifferentiableAt.sum_section (s := Finset.univ) (fun j hj => hterm j))
  have heq : D.val σ q = D.val (∑ j : Fin r, f j • s j) q := by
    apply D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hσ hsumdiff Filter.univ_mem
    simpa [e, f, s, fiberFrame, sectionComponent] using
      (e.eventually_eq_localFrame_sum_coeff_smul (I := 𝓡 4) bF.toBasis (s := σ) hq)
  have hdelta (j : Fin r) : e.localFrameCoeff (𝓡 4) bF.toBasis i q (s j q) = if i = j then 1 else 0 := by
    rw [e.localFrameCoeff_apply_of_mem_baseSet bF.toBasis hq (s j) i]
    simp [s, fiberFrame, e, hq, Finsupp.single_apply, eq_comm]
  have hDsum := hsum Finset.univ
  have hleib (j : Fin r) := D.val.isCovariantDerivativeOnUniv.leibniz (hs j) (hf j)
  calc
    _ = ∑ j : Fin r, (f j q * e.localFrameCoeff (𝓡 4) bF.toBasis i q (D.val (s j) q v) +
        mvfderiv (𝓡 4) (f j) q v * (if i = j then 1 else 0)) := by
      rw [heq, hDsum]
      simp only [ContinuousLinearMap.sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [hleib j]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul]
      change f j q * e.localFrameCoeff (𝓡 4) bF.toBasis i q (D.val (s j) q v) +
        mvfderiv (𝓡 4) (f j) q v * e.localFrameCoeff (𝓡 4) bF.toBasis i q (s j q) = _
      rw [hdelta j]
    _ = _ := by
      change (∑ j : Fin r, (f j q * e.localFrameCoeff (𝓡 4) bF.toBasis i q (D.val (s j) q v) +
        mvfderiv (𝓡 4) (f j) q v * (if i = j then 1 else 0))) =
        mvfderiv (𝓡 4) (f i) q v + ∑ j : Fin r,
          e.localFrameCoeff (𝓡 4) bF.toBasis i q (D.val (s j) q v) * f j q
      have hd : (∑ j : Fin r, mvfderiv (𝓡 4) (f j) q v * (if i = j then 1 else 0)) =
          mvfderiv (𝓡 4) (f i) q v := by
        rw [Finset.sum_eq_single i]
        · simp only [ite_true, mul_one]
        · intro j hj hji
          simp only [Ne.symm hji, ite_false, mul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      rw [Finset.sum_add_distrib, hd, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_comm _ _


theorem connectionCoefficient_contMDiffOn :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; ∀ {r : ℕ} (a : ASDGeometry.Complement G) (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel), ∀ (A : E.NativeConnection) (D : ASDAdjoint.NativeAdjointConnection E J A) (U : Set (ASDGeometry.Complement G)), IsOpen U → U ⊆ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet → ∀ (X : CovariantSobolev.VectorField (n := 4) (M := ASDGeometry.Complement G)), ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞ (fun q => (⟨q, X q⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U → ∀ (i j : Fin r), ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ (fun q => connectionCoefficient E J A D a bF i j q (X q)) U := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  intro r a bF A D U hU hsub X hX i j
  have hframe := (fiberFrame_contMDiffOn E J a bF j).mono hsub
  have hD := AdjointConnectionLocalRegularity.nativeAdjointConnection_contMDiffOn E J A D U hU
  have hcov := hD.contMDiff (σ := fiberFrame E J a bF j) (by simpa using hframe)
  have happ := hcov.clm_bundle_apply hX
  exact sectionComponent_contMDiffOn E J a bF U hU hsub (fun q => D.val (fiberFrame E J a bF j) q (X q)) happ i

run_cmd do let err ← IO.getStderr; err.putStrLn "B41:SMOOTH:NOT_PASS"; err.flush
run_cmd do let err ← IO.getStderr; err.putStrLn "B41:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.AdjointConnectionCoordinates
