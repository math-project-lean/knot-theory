import KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator
import KnotHolonomy.ProofExecution20261113.TrivialAmbientFramedReference
import Mathlib.Tactic.FinCases

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

namespace KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalPrescriptionPreservesTheActualSU2Reduction

universe u

private theorem det_add_scaled {V : Type u} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (D : V [⋀^Fin 2]→L[ℂ] ℂ) (z : ℂ) (x y a b v w : V)
    (h : D ![v,y] + D ![x,w] = 0) :
    D ![a,y] + D ![x,b] = D ![a + z • v,y] + D ![x,b + z • w] := by
  have e₀ (t : V) : Function.update ![x,y] 0 t = ![t,y] := by
    funext i
    fin_cases i <;> rfl
  have e₁ (t : V) : Function.update ![x,y] 1 t = ![x,t] := by
    funext i
    fin_cases i <;> rfl
  have e (i : Fin 2) (s t : V) :
      D (Function.update ![x,y] i (s + z • t)) =
        D (Function.update ![x,y] i s) + z * D (Function.update ![x,y] i t) := by
    rw [D.map_update_add, D.map_update_smul, smul_eq_mul]
  have ea := e 0 a v
  have eb := e 1 b w
  simp only [e₀] at ea
  simp only [e₁] at eb
  rw [ea, eb, add_add_add_comm, ← mul_add, h, mul_zero, add_zero]

private theorem local_derivative {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    (f g : M → SU2Model) (P : SU2Model →L[ℝ] SU2Model) (q : M)
    (hf : MDifferentiableAt (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) 𝓘(ℝ, SU2Model) f q)
    (he : g =ᶠ[𝓝 q] P ∘ f) (v : TangentSpace (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) q) :
    mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) g q v = P (mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) f q v) := by
  have h₁ : mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) g q v = mvfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (P ∘ f) q v := by
    unfold mvfderiv
    rw [he.mfderiv_eq (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (I' := 𝓘(ℝ, SU2Model))]
    rfl
  rw [h₁, mvfderiv_comp_apply q P.differentiableAt.mdifferentiableAt hf v,
    mvfderiv_eq_fderiv, P.fderiv]
  rfl

theorem ambient_diagonal_prescription_preserves_the_actual_su2_reduction :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (A : ASDReference.AmbientConnection E),
    (∀ σ q v, A σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) →
    ASDReference.AmbientSU2Condition E A ∧ ASDReference.ParallelReduction E R A ∧
    (∀ σ (q : R.neighborhood) v,
      A σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
        b q.val v • ASDReference.residueAction E R q (σ q.val)) := by
  intro K d G
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  let := G.ambientCharts
  let := G.ambientManifold
  let := E.bundle.normedFiber
  let := E.bundle.hermitianFiber
  let := E.bundle.realNormedFiber
  let := E.bundle.scalarTower
  let := E.bundle.totalTopology
  let := E.bundle.fiberBundle
  let := E.bundle.complexVectorBundle
  let := E.bundle.realVectorBundle
  let := E.bundle.smoothVectorBundle
  let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
    (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  let J := fun v : SU2Model =>
    Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
  let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
    E.outer.symmL ℂ q (J (C q v))
  dsimp only
  intro U hU
  let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
  have hE := TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G
  have hR := TrivialNormalReduction.trivialNormalReduction_spec.{u} G U hU
  have hbase (q : Completion.Ambient d) : q ∈ E.outer.baseSet := by
    have he : E.outer.baseSet = Set.univ := hE.2.1
    rw [he]
    exact Set.mem_univ q
  have hC (q : Completion.Ambient d) (v : E.AmbientFiber q) :
      C q v = E.outer.continuousLinearMapAt ℂ q v :=
    (Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase q) v).symm
  have hSC (q : Completion.Ambient d) (v : E.AmbientFiber q) :
      E.outer.symmL ℂ q (C q v) = v := by
    rw [hC]
    exact E.outer.symmL_continuousLinearMapAt (hbase q) _
  have hCS (q : Completion.Ambient d) (v : SU2Model) :
      C q (E.outer.symmL ℂ q v) = v := by
    rw [hC]
    exact E.outer.continuousLinearMapAt_symmL (hbase q) _
  have hP (q : R.neighborhood) (v : E.AmbientFiber q.val) :
      R.projection q v =
        E.outer.symmL ℂ q.val (C q.val v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) := by
    exact (congrArg (R.projection q) (hSC q.val v)).symm.trans (hR.1.2 q (C q.val v))
  intro b A hA
  let B := TrivialAmbientFramedReference.ambientFlatReference.{u} G
  have hB := TrivialAmbientFramedReference.ambientFlatReference_spec.{u} G
  have hsu : ASDReference.AmbientSU2Condition E B := hB.1.1
  have hcoord (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d)
      (v : TangentSpace (𝓡 4) q) :
      C q (B σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v := hB.2 σ q v
  have hm := OriginalTrivialNormalResidueHasItsActualGlobalGenerator.trivial_normal_residue_has_its_actual_global_generator.{u} G U hU
  have hr (q : R.neighborhood) (v : E.AmbientFiber q.val) :
      ASDReference.residueAction E R q v = H q.val v := hm.2.2.1 q v
  have hz (q : Completion.Ambient d) (z : ℂ) (v : E.AmbientFiber q) :
      H q (z • v) = z • H q v := hm.2.2.2.2.2.1 q z v
  have hi (q : Completion.Ambient d) (x y : E.AmbientFiber q) :
      inner ℂ (H q x) y + inner ℂ x (H q y) = 0 := hm.2.2.2.2.2.2.1 q x y
  have hd (q : Completion.Ambient d) (x y : E.AmbientFiber q) :
      E.bundle.determinant q ![H q x,y] + E.bundle.determinant q ![x,H q y] = 0 :=
    hm.2.2.2.2.2.2.2.1 q x y
  have hp (q : R.neighborhood) (v : E.AmbientFiber q.val) :
      H q.val (R.projection q v) = R.projection q (H q.val v) :=
    hm.2.2.2.2.2.2.2.2 q v
  have ha (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d)
      (v : TangentSpace (𝓡 4) q) :
      A σ q v = B σ q v + (↑(b q v) : ℂ) • H q (σ q) := by
    rw [show (↑(b q v) : ℂ) • H q (σ q) = b q v • H q (σ q) from
      IsScalarTower.algebraMap_smul ℂ (b q v) (H q (σ q))]
    exact hA σ q v
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro f s hf hs q v
    rw [ha, ha, hsu.1 f s hf hs q v, hz, smul_add,
      smul_comm (↑(b q v) : ℂ) (f q), add_right_comm]
  · intro s t hs ht q v
    rw [hsu.2.1 s t hs ht q v, ha, ha, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal, add_add_add_comm,
      ← mul_add, hi, mul_zero, add_zero]
  · intro s t hs ht q v
    rw [hsu.2.2 s t hs ht q v, ha, ha]
    exact det_add_scaled (E.bundle.determinant q) (b q v) (s q) (t q)
      (B s q v) (B t q v) _ _ (hd q (s q) (t q))
  · intro s hs q v
    let := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
    let P : SU2Model →L[ℝ] SU2Model :=
      ((EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).smulRight
        (EuclideanSpace.basisFun (Fin 2) ℂ 0)).restrictScalars ℝ
    have hproj (p : R.neighborhood) (x : E.AmbientFiber p.val) :
        C p.val (R.projection p x) = P (C p.val x) := by
      rw [hP]
      exact hCS p.val (P (C p.val x))
    have hval (p : R.neighborhood) :
        ASDReference.projectedSection E R s p.val = R.projection p (s p.val) := by
      simp only [ASDReference.projectedSection, dite_eq_left p.property]
      rfl
    have he : (fun p => C p (ASDReference.projectedSection E R s p)) =ᶠ[𝓝 q.val]
        P ∘ (fun p => C p (s p)) := by
      filter_upwards [R.neighborhood.isOpen.mem_nhds q.property] with p h
      exact (congrArg (C p) (hval ⟨p,h⟩)).trans (hproj ⟨p,h⟩ (s p))
    have hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (fun p => C p (s p)) q.val := by
      have h := (E.outer.contMDiffAt_section_iff (IB := 𝓡 4) (hbase q.val)).mp hs.contMDiffAt
      exact h.mdifferentiableAt (by simp)
    have flat : B (ASDReference.projectedSection E R s) q.val v =
        R.projection q (B s q.val v) := by
      have hinj : Function.Injective (C q.val) :=
        Function.LeftInverse.injective (g := E.outer.symmL ℂ q.val) (hSC q.val)
      apply hinj
      rw [hproj, hcoord, hcoord]
      exact local_derivative _ _ P q.val hf he v
    change A (ASDReference.projectedSection E R s) q.val v = R.projection q (A s q.val v)
    rw [ha, ha, flat, hval q, hp, map_add, map_smul]
  · intro s q v
    rw [hr q]
    exact hA s q.val v

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ)
      (A : ASDReference.AmbientConnection E),
    (∀ σ q v, A σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) →
    ASDReference.AmbientSU2Condition E A ∧ ASDReference.ParallelReduction E R A ∧
    (∀ σ (q : R.neighborhood) v,
      A σ q.val v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val v +
        b q.val v • ASDReference.residueAction E R q (σ q.val)) := ambient_diagonal_prescription_preserves_the_actual_su2_reduction.{u}

end KnotHolonomy.ProofExecution20261113.OriginalAmbientDiagonalPrescriptionPreservesTheActualSU2Reduction
