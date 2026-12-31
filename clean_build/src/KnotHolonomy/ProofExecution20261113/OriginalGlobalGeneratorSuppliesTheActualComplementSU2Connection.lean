import KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualComplementDiagonalConnection
import KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator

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

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualComplementSU2Connection

universe u

private theorem det_add_scaled {V : Type u} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    (D : V [⋀^Fin 2]→L[ℂ] ℂ) (z : ℂ) (x y a b v w : V)
    (h : D ![v,y] + D ![x,w] = 0) :
    D ![a,y] + D ![x,b] = D ![a + z • v,y] + D ![x,b + z • w] := by
  have e₀ (t : V) : Function.update ![x,y] 0 t = ![t,y] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [Subsingleton.elim j 0]
      rfl
  have e₁ (t : V) : Function.update ![x,y] 1 t = ![x,t] := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · rw [Subsingleton.elim j 0]
      rfl
  have e (i : Fin 2) (s t : V) :
      D (Function.update ![x,y] i (s + z • t)) =
        D (Function.update ![x,y] i s) + z * D (Function.update ![x,y] i t) := by
    rw [D.map_update_add, D.map_update_smul, smul_eq_mul]
  have ea := e 0 a v
  have eb := e 1 b w
  simp only [e₀] at ea
  simp only [e₁] at eb
  rw [ea, eb, add_add_add_comm, ← mul_add, h, mul_zero, add_zero]

private theorem inner_add_scaled {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (r : ℝ) (x y a b v w : V) (h : inner ℂ v y + inner ℂ x w = 0) :
    inner ℂ a y + inner ℂ x b =
      inner ℂ (a + (r : ℂ) • v) y + inner ℂ x (b + (r : ℂ) • w) := by
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, add_add_add_comm, ← mul_add, h, mul_zero, add_zero]

theorem global_generator_supplies_the_actual_complement_su2_connection :
∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let _R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) →
    ∃ B : ASDConfiguration.SmoothSU2Connection E,
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
      (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
        ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
            TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
              (mfderiv (𝓡 4) (𝓡 4)
                (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) ∧
      ∃ A : ASDConfiguration.SmoothSU2Connection E,
        (∀ σ q v, A.val.val σ q v = B.val.val σ q v + a q v • (show E.Fiber q from H q.val (σ q))) ∧
        (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
            (q : ASDGeometry.Complement G),
          Co (fun y => A.val.val σ y (X y)) q =
            mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) := by
  intro K d G E Co C J H U hU _R a ha
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := E.bundle.normedFiber
  let _ := E.bundle.hermitianFiber
  let _ := E.bundle.realNormedFiber
  let _ := E.bundle.scalarTower
  let _ := E.bundle.totalTopology
  let _ := E.bundle.fiberBundle
  let _ := E.bundle.complexVectorBundle
  let _ := E.bundle.realVectorBundle
  let _ := E.bundle.smoothVectorBundle
  obtain ⟨B, hB, hfield, hflat, hres, A, hA, hcoord⟩ :=
    OriginalGlobalGeneratorSuppliesTheActualComplementDiagonalConnection.global_generator_supplies_the_actual_complement_diagonal_connection.{u} G U hU a ha
  have hgen := OriginalTrivialNormalResidueHasItsActualGlobalGenerator.trivial_normal_residue_has_its_actual_global_generator.{u} G U hU
  let W (q : ASDGeometry.Complement G) (x : E.Fiber q) : E.Fiber q := H q.val x
  have hz (q : ASDGeometry.Complement G) (z : ℂ) (x : E.Fiber q) :
      W q (z • x) = z • W q x := hgen.2.2.2.2.2.1 q.val z x
  have hi (q : ASDGeometry.Complement G) (x y : E.Fiber q) :
      inner ℂ (W q x) y + inner ℂ x (W q y) = 0 := hgen.2.2.2.2.2.2.1 q.val x y
  have hd (q : ASDGeometry.Complement G) (x y : E.Fiber q) :
      E.Determinant q (W q x) y + E.Determinant q x (W q y) = 0 :=
    hgen.2.2.2.2.2.2.2.1 q.val x y
  have hdiag (σ : ∀ q, E.Fiber q) (q : ASDGeometry.Complement G)
      (v : TangentSpace (𝓡 4) q) :
      A.val σ q v = B.val.val σ q v + (↑(a q v) : ℂ) • W q (σ q) := by
    rw [show (↑(a q v) : ℂ) • W q (σ q) = a q v • W q (σ q) from
      IsScalarTower.algebraMap_smul ℂ (a q v) (W q (σ q))]
    exact hA σ q v
  refine ⟨B, hB, hfield, hflat, hres, ⟨A, ?_, ?_, ?_⟩, hA, hcoord⟩
  · intro f s hf hs q v
    rw [hdiag (fun p => f p • s p) q v, hdiag s q v, B.property.1 f s hf hs q v, hz, smul_add,
      smul_comm (↑(a q v) : ℂ) (f q), add_right_comm]
  · intro s t hs ht q v
    rw [B.property.2.1 s t hs ht q v, hdiag s q v, hdiag t q v]
    exact inner_add_scaled (a q v) (s q) (t q) (B.val.val s q v) (B.val.val t q v)
      (W q (s q)) (W q (t q)) (hi q (s q) (t q))
  · intro s t hs ht q v
    rw [B.property.2.2 s t hs ht q v, hdiag s q v, hdiag t q v]
    exact det_add_scaled (E.bundle.determinant q.val) (a q v) (s q) (t q)
      (B.val.val s q v) (B.val.val t q v) (W q (s q)) (W q (t q)) (hd q (s q) (t q))

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := E.bundle.normedFiber; letI := E.bundle.hermitianFiber
    letI := E.bundle.realNormedFiber; letI := E.bundle.scalarTower
    letI := E.bundle.totalTopology; letI := E.bundle.fiberBundle
    letI := E.bundle.complexVectorBundle; letI := E.bundle.realVectorBundle
    letI := E.bundle.smoothVectorBundle
    let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
      (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let C := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      (E.outer (⟨q, v⟩ : TotalSpace SU2Model E.AmbientFiber)).2
    let J := fun v : SU2Model =>
      Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let H := fun (q : Completion.Ambient d) (v : E.AmbientFiber q) =>
      E.outer.symmL ℂ q (J (C q v))
    ∀ (U : TopologicalSpace.Opens (Completion.Ambient d))
      (hU : Set.range (Completion.surfaceMap d) ⊆ (U : Set _)),
    let _R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => a p (X p)) q) →
    ∃ B : ASDConfiguration.SmoothSU2Connection E,
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) ∧
      ASDClosedGraph.CurvatureRepresents E B.val.val 0 ∧
      (∀ (σ : ∀ p, E.AmbientFiber p), ASDReference.SmoothAmbientSection E σ →
        ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
          (show E.AmbientFiber q.val from B.val.val (fun p => σ p.val) q v) =
            TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q.val
              (mfderiv (𝓡 4) (𝓡 4)
                (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q v)) ∧
      ∃ A : ASDConfiguration.SmoothSU2Connection E,
        (∀ σ q v, A.val.val σ q v = B.val.val σ q v + a q v • (show E.Fiber q from H q.val (σ q))) ∧
        (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
            (q : ASDGeometry.Complement G),
          Co (fun y => A.val.val σ y (X y)) q =
            mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) := global_generator_supplies_the_actual_complement_su2_connection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualComplementSU2Connection
