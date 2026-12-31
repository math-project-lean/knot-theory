import KnotHolonomy.ProofExecution20261113.TrivialFramedSU2Bundle
import KnotHolonomy.FullContracts20261013.ASDCharacteristicNumbers
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Module
open scoped BigOperators Topology ContDiff Manifold Bundle Matrix
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113

namespace KnotHolonomy.ProofExecution20261113.TrivialAmbientFramedReference
run_cmd do let err ← IO.getStderr; err.putStrLn "B67_BOUNDARY:BEGIN:NOT_PASS"; err.flush

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

/-- The literal global-coordinate identity, on every section, point and vector.
This is intentionally stronger than compatibility on smooth sections. -/
def FlatAmbientFrameFormula
    (B : ASDReference.AmbientConnection (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G)) : Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  exact ∀ (σ : ∀ q : Completion.Ambient d, E.AmbientFiber q)
      (q : Completion.Ambient d) (v : TangentSpace (𝓡 4) q),
    (E.outer (⟨q, B σ q v⟩ : TotalSpace SU2Model E.AmbientFiber)).2 =
      mvfderiv (𝓡 4)
        (fun p => (E.outer (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)).2) q v

/-- The all-section frame derivative, before proving the native laws. The
original bundle dictionaries and its actual outer frame are retained. -/
private def frameDerivative :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (σ : ∀ q : Completion.Ambient d,
      (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber q) →
    (q : Completion.Ambient d) → TangentSpace (𝓡 4) q →L[ℝ]
      (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro σ q
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  exact ((E.outer.symmL ℂ q).restrictScalars ℝ).comp
    (mvfderiv (𝓡 4)
      (fun p => (E.outer (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)).2) q)

/-- Pointwise inversion of the actual chosen outer frame. -/
private theorem frameDerivative_coordinates :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (σ : ∀ q : Completion.Ambient d,
      (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber q)
      (q : Completion.Ambient d) (v : TangentSpace (𝓡 4) q),
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    (E.outer (⟨q, frameDerivative G σ q v⟩ : TotalSpace SU2Model E.AmbientFiber)).2 =
      mvfderiv (𝓡 4)
        (fun p => (E.outer (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)).2) q v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro σ q v
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hbase : q ∈ E.outer.baseSet := by
    have h := (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1
    rw [h]
    exact Set.mem_univ q
  dsimp only
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer hbase]
  change E.outer.continuousLinearMapAt ℂ q
    (E.outer.symmL ℂ q (mvfderiv (𝓡 4)
      (fun p => (E.outer (⟨p, σ p⟩ : TotalSpace SU2Model E.AmbientFiber)).2) q v)) = _
  exact E.outer.continuousLinearMapAt_symmL hbase _

/-- The native condition uses differentiability at a point, not a global
smoothness assumption. -/
private theorem frameDerivative_isCovariant :
    letI := G.ambientCharts
    letI := G.ambientManifold
    IsCovariantDerivativeOn SU2Model (frameDerivative.{u} G) Set.univ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hbase (q : Completion.Ambient d) : q ∈ E.outer.baseSet := by
    have h := (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1
    rw [h]
    exact Set.mem_univ q
  let C := fun (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d) =>
    (E.outer (⟨q, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  have hcoord (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d)
      (hσ : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)) q) :
      MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (C σ) q := by
    exact (E.outer.mdifferentiableAt_section_iff (IB := 𝓡 4) σ (hbase q)).mp hσ
  have hC (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d) :
      C σ q = E.outer.continuousLinearMapAt ℂ q (σ q) := by
    exact (Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase q) (σ q)).symm
  have hsum (σ τ : ∀ q, E.AmbientFiber q) : C (σ + τ) = C σ + C τ := by
    funext x
    simp only [hC, Pi.add_apply, map_add]
  have hprod (g : Completion.Ambient d → ℝ) (σ : ∀ q, E.AmbientFiber q) :
      C (g • σ) = g • C σ := by
    funext x
    rw [hC (g • σ) x]
    change E.outer.continuousLinearMapAt ℂ x (g x • σ x) = g x • C σ x
    rw [hC σ x]
    exact ((E.outer.continuousLinearMapAt ℂ x).restrictScalars ℝ).map_smul (g x) (σ x)
  constructor
  · intro σ τ q hσ hτ hq
    have hσ' := hcoord σ q hσ
    have hτ' := hcoord τ q hτ
    ext v
    simp only [frameDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.add_apply]
    change E.outer.symmL ℂ q (mvfderiv (𝓡 4) (C (σ + τ)) q v) = _
    rw [hsum, mvfderiv_add hσ' hτ']
    simp [C, E]
  · intro σ g q hσ hg hq
    have hσ' := hcoord σ q hσ
    ext v
    simp only [frameDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply]
    change E.outer.symmL ℂ q (mvfderiv (𝓡 4) (C (g • σ)) q v) = _
    rw [hprod, mvfderiv_smul hg hσ']
    have hreal (r : ℝ) (z : SU2Model) :
        E.outer.symmL ℂ q (r • z) = r • E.outer.symmL ℂ q z :=
      ((E.outer.symmL ℂ q).restrictScalars ℝ).map_smul r z
    have hinv : E.outer.symmL ℂ q (C σ q) = σ q := by
      rw [hC]
      exact E.outer.symmL_continuousLinearMapAt (hbase q) _
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, map_add, hreal, hinv]
    rfl

/-- Native connection on the literal B66-selected ambient bundle. -/
private def frameNativeConnection :
    ASDReference.AmbientConnection (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact ⟨frameDerivative.{u} G, frameDerivative_isCovariant.{u} G⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "B67_BOUNDARY:FRAME_OPERATOR_DRAFT:NOT_PASS"; err.flush

section ModelDifferential
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M]

/-- Transport a fixed real-bilinear Fréchet derivative through the actual
manifold derivative and the canonical target tangent-space equivalence. -/
private theorem mvfderiv_fixed_bilinear
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (b : A × B → C) (hb : IsBoundedBilinearMap ℝ b)
    (f : M → A) (g : M → B)
    (q : M)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, A) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, B) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => b (f x, g x)) q v =
      b (f q, mvfderiv (𝓡 4) g q v) +
      b (mvfderiv (𝓡 4) f q v, g q) := by
  let p : M → A × B := fun x => (f x, g x)
  have hp : MDifferentiableAt (𝓡 4) 𝓘(ℝ, A × B) p q := by
    apply (mdifferentiableAt_prod_module_iff p).2
    exact ⟨by simpa [p, Function.comp_def] using hf, by simpa [p, Function.comp_def] using hg⟩
  have hfst := mvfderiv_comp_apply q
    ((ContinuousLinearMap.fst ℝ A B).differentiableAt.mdifferentiableAt) hp v
  have hsnd := mvfderiv_comp_apply q
    ((ContinuousLinearMap.snd ℝ A B).differentiableAt.mdifferentiableAt) hp v
  have hfst' : (NormedSpace.fromTangentSpace (p q)
      (mfderiv (𝓡 4) 𝓘(ℝ, A × B) p q v)).1 = mvfderiv (𝓡 4) f q v := by
    simpa [p, mvfderiv_eq_fderiv, Function.comp_def, ContinuousLinearMap.comp_apply, fderiv_fst] using hfst.symm
  have hsnd' : (NormedSpace.fromTangentSpace (p q)
      (mfderiv (𝓡 4) 𝓘(ℝ, A × B) p q v)).2 = mvfderiv (𝓡 4) g q v := by
    simpa [p, mvfderiv_eq_fderiv, Function.comp_def, ContinuousLinearMap.comp_apply, fderiv_snd] using hsnd.symm
  have hpvalue : NormedSpace.fromTangentSpace (p q)
      (mfderiv (𝓡 4) 𝓘(ℝ, A × B) p q v) =
      (mvfderiv (𝓡 4) f q v, mvfderiv (𝓡 4) g q v) :=
    Prod.ext hfst' hsnd'
  have hcomp := mvfderiv_comp_apply q ((hb.differentiableAt (p q)).mdifferentiableAt) hp v
  rw [mvfderiv_eq_fderiv, hb.fderiv] at hcomp
  simpa [p, Function.comp_def, ContinuousLinearMap.comp_apply, hpvalue,
    IsBoundedBilinearMap.deriv_apply] using hcomp

/-- Complex scalar multiplication is differentiated as a bounded real-bilinear
map; the complex coefficient is never treated as the real base field. -/
private theorem mvfderiv_complex_smul
    (f : M → ℂ) (g : M → SU2Model)
    (q : M)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => f x • g x) q v =
      f q • mvfderiv (𝓡 4) g q v + (mvfderiv (𝓡 4) f q v) • g q := by
  exact mvfderiv_fixed_bilinear (M := M) (fun p : ℂ × SU2Model => p.1 • p.2)
    (isBoundedBilinearMap_smul (𝕜 := ℝ) (A := ℂ)) f g q hf hg v

private theorem mvfderiv_complex_mul
    (f g : M → ℂ) (q : M)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => f x * g x) q v =
      f q * mvfderiv (𝓡 4) g q v + mvfderiv (𝓡 4) f q v * g q := by
  exact mvfderiv_fixed_bilinear (M := M) (fun p : ℂ × ℂ => p.1 * p.2)
    (isBoundedBilinearMap_mul (𝕜 := ℝ) (A := ℂ)) f g q hf hg v

/-- The complex Hermitian pairing is differentiated over ℝ, using the
actual inner-product Fréchet derivative and the canonical tangent transport. -/
private theorem mvfderiv_model_inner
    (f g : M → SU2Model) (q : M)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => inner ℂ (f x) (g x)) q v =
      inner ℂ (mvfderiv (𝓡 4) f q v) (g q) +
      inner ℂ (f q) (mvfderiv (𝓡 4) g q v) := by
  let p : SU2Model × SU2Model := (f q, g q)
  have hinner := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).inner ℂ
    (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hderiv : fderiv ℝ (fun t : SU2Model × SU2Model => inner ℂ t.1 t.2) p =
      fderivInnerCLM ℂ p := by
    simpa using hinner.fderiv
  have hbil := mvfderiv_fixed_bilinear (M := M)
    (fun t : SU2Model × SU2Model => inner ℂ t.1 t.2)
    (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := SU2Model)) f g q hf hg v
  calc
    mvfderiv (𝓡 4) (fun x => inner ℂ (f x) (g x)) q v =
        fderiv ℝ (fun t : SU2Model × SU2Model => inner ℂ t.1 t.2) p
          (mvfderiv (𝓡 4) f q v, mvfderiv (𝓡 4) g q v) := by
            rw [hderiv]
            simpa [p, fderivInnerCLM_apply, add_comm] using hbil
    _ = inner ℂ (mvfderiv (𝓡 4) f q v) (g q) +
          inner ℂ (f q) (mvfderiv (𝓡 4) g q v) := by
            rw [hderiv]
            simp [p, fderivInnerCLM_apply, add_comm]

private theorem mvfderiv_model_coord
    (f : M → SU2Model) (q : M)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) f q)
    (i : Fin 2) (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => f x i) q v = mvfderiv (𝓡 4) f q v i := by
  let P := (EuclideanSpace.proj i : SU2Model →L[ℂ] ℂ).restrictScalars ℝ
  have h := mvfderiv_comp_apply q (P.differentiableAt.mdifferentiableAt) hf v
  have hP : fderiv ℝ (fun z : SU2Model => z i) (f q) = P := by
    simpa [P] using P.fderiv (x := f q)
  simpa [P, Function.comp_def, mvfderiv_eq_fderiv, mfderiv_eq_fderiv, mvfderiv,
    ContinuousLinearMap.comp_apply, hP] using h

/-- Standard determinant on the actual fixed rank-two model. -/
private def modelDet (z w : SU2Model) : ℂ := z 0 * w 1 - z 1 * w 0

private theorem mvfderiv_model_det
    (f g : M → SU2Model) (q : M)
    (hf : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) f q)
    (hg : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) g q)
    (v : TangentSpace (𝓡 4) q) :
    mvfderiv (𝓡 4) (fun x => modelDet (f x) (g x)) q v =
      modelDet (mvfderiv (𝓡 4) f q v) (g q) +
      modelDet (f q) (mvfderiv (𝓡 4) g q v) := by
  have hf0 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => f x 0) q := by
    exact (((EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.mdifferentiableAt).comp q hf
  have hf1 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => f x 1) q := by
    exact (((EuclideanSpace.proj 1 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.mdifferentiableAt).comp q hf
  have hg0 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => g x 0) q := by
    exact (((EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.mdifferentiableAt).comp q hg
  have hg1 : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => g x 1) q := by
    exact (((EuclideanSpace.proj 1 : SU2Model →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt.mdifferentiableAt).comp q hg
  have hleft : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => f x 0 * g x 1) q := hf0.mul hg1
  have hright : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℂ) (fun x => f x 1 * g x 0) q := hf1.mul hg0
  change mvfderiv (𝓡 4) ((fun x => f x 0 * g x 1) - (fun x => f x 1 * g x 0)) q v = _
  rw [mvfderiv_sub hleft hright]
  simp only [ContinuousLinearMap.sub_apply]
  rw [mvfderiv_complex_mul _ _ q hf0 hg1, mvfderiv_complex_mul _ _ q hf1 hg0]
  simp only [mvfderiv_model_coord _ q hf, mvfderiv_model_coord _ q hg, modelDet]
  ring



end ModelDifferential

/-- The full original Hom-bundle section is smooth, not only its values
at fixed tangent vectors. -/
private theorem frameNativeConnection_smooth :
    letI := G.ambientCharts
    letI := G.ambientManifold
    CovariantDerivative.ContMDiffCovariantDerivative (frameNativeConnection.{u} G) ∞ := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  letI : ∀ q, NormedAddCommGroup
      ((TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber q) := E.bundle.normedFiber
  letI : ∀ q, NormedSpace ℝ
      ((TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber q) := E.bundle.realNormedFiber
  letI : TopologicalSpace (TotalSpace SU2Model
      (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber) := E.bundle.totalTopology
  letI : FiberBundle SU2Model
      (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber := E.bundle.fiberBundle
  letI : VectorBundle ℝ SU2Model
      (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber := E.bundle.realVectorBundle
  letI : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
      (fun x : Completion.Ambient d => TangentSpace (𝓡 4) x →L[ℝ]
        (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber x)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
      (Model 4) (TangentSpace (𝓡 4)) SU2Model
      (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G).AmbientFiber
  have hbase (q : Completion.Ambient d) : q ∈ E.outer.baseSet := by
    have h := (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1
    rw [h]
    exact Set.mem_univ q
  constructor
  constructor
  intro σ hσ
  have hσ' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)) := by
    simpa [contMDiffOn_univ] using hσ
  let F : Completion.Ambient d → SU2Model := fun x =>
    (E.outer (⟨x, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  have hF : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ F := by
    intro x
    exact (E.outer.contMDiffAt_section_iff (IB := 𝓡 4) (hbase x)).mp hσ'.contMDiffAt
  have hder := LocalTangentCalculus.local_mvfderiv_evaluation_contMDiffOn
    Set.univ isOpen_univ F (by simpa [contMDiffOn_univ] using hF)
  intro q hq
  apply ContMDiffAt.contMDiffWithinAt
  rw [Bundle.contMDiffAt_section]
  change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model) ∞
    (fun x => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4))
      SU2Model E.AmbientFiber q x q x (frameDerivative.{u} G σ x)) q
  apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
  intro w
  let et := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := Completion.Ambient d)) q
  let ef := trivializationAt SU2Model E.AmbientFiber q
  have hqt : q ∈ et.baseSet := mem_baseSet_trivializationAt _ _ q
  have hqf : q ∈ ef.baseSet := mem_baseSet_trivializationAt _ _ q
  have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Model 4)) (𝓡 4).tangent ∞
      et.toOpenPartialHomeomorph.symm (q, w) :=
    (et.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
      (et.open_target.mem_nhds (et.mem_target.mpr hqt))
  have hframe := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
  have hframe' : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, et.symmL ℝ x w⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q := by
    apply hframe.congr_of_eventuallyEq
    filter_upwards [et.open_baseSet.mem_nhds hqt] with x hx
    rw [et.symmL_apply hx]
    simpa only [Function.comp_apply, id_eq] using et.mk_symm hx w
  have hmodel := ((hder _ (Set.mem_univ _)).contMDiffAt (by simpa using (univ_mem : Set.univ ∈ 𝓝 _))).comp q hframe'
  let z : ∀ x, E.AmbientFiber x := fun x =>
    E.outer.symmL ℂ x (mvfderiv (𝓡 4) F x (et.symmL ℝ x w))
  have hzcoord : (fun x => (E.outer (⟨x, z x⟩ : TotalSpace SU2Model E.AmbientFiber)).2) =
      (fun x => mvfderiv (𝓡 4) F x (et.symmL ℝ x w)) := by
    funext x
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase x)]
    exact E.outer.continuousLinearMapAt_symmL (hbase x) _
  have hz : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (⟨x, z x⟩ : TotalSpace SU2Model E.AmbientFiber)) q := by
    apply (E.outer.contMDiffAt_section_iff (IB := 𝓡 4) (hbase q)).mpr
    rw [hzcoord]
    exact hmodel
  have hcoord := (ef.contMDiffAt_section_iff (IB := 𝓡 4) hqf).mp hz
  apply hcoord.congr_of_eventuallyEq
  filter_upwards [et.open_baseSet.mem_nhds hqt, ef.open_baseSet.mem_nhds hqf] with x hxt hxf
  simp [ContinuousLinearMap.inCoordinates, frameDerivative, F, z, et, ef, hxt, hxf,
    Bundle.Trivialization.linearMapAt_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', E] <;> rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B67_BOUNDARY:HOM_DRAFT:NOT_PASS"; err.flush

/-- Complex, Hermitian and determinant compatibility of the actual flat
operator, using the global unitary and determinant values of B66. -/
private theorem frameNativeConnection_su2 :
    ASDReference.AmbientSU2Condition (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G)
      (frameNativeConnection.{u} G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hspec := TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G
  have hbase (q : Completion.Ambient d) : q ∈ E.outer.baseSet := by
    rw [hspec.2.1]
    exact Set.mem_univ q
  let C := fun (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d) =>
    (E.outer (⟨q, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  have hC (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d) :
      C σ q = E.outer.continuousLinearMapAt ℂ q (σ q) := by
    exact (Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase q) (σ q)).symm
  have hinv (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d) :
      E.outer.symmL ℂ q (C σ q) = σ q := by
    rw [hC]
    exact E.outer.symmL_continuousLinearMapAt (hbase q) _
  have hdiff (σ : ∀ q, E.AmbientFiber q) (hσ : ASDReference.SmoothAmbientSection E σ)
      (q : Completion.Ambient d) : MDifferentiableAt (𝓡 4) 𝓘(ℝ, SU2Model) (C σ) q := by
    have hs := (E.outer.contMDiffAt_section_iff (IB := 𝓡 4) (hbase q)).mp hσ.contMDiffAt
    exact hs.mdifferentiableAt (by simp)
  have hder (σ : ∀ q, E.AmbientFiber q) (q : Completion.Ambient d)
      (v : TangentSpace (𝓡 4) q) :
      E.outer.continuousLinearMapAt ℂ q (frameNativeConnection.{u} G σ q v) =
        mvfderiv (𝓡 4) (C σ) q v := by
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase q)]
    exact frameDerivative_coordinates.{u} G σ q v
  have hinner (q : Completion.Ambient d) (x y : E.AmbientFiber q) :
      inner ℂ x y = inner ℂ (E.outer.continuousLinearMapAt ℂ q x)
        (E.outer.continuousLinearMapAt ℂ q y) := by
    have hu := hspec.2.2.2.1 q (E.outer.continuousLinearMapAt ℂ q x)
      (E.outer.continuousLinearMapAt ℂ q y)
    change inner ℂ (E.outer.symmL ℂ q (E.outer.continuousLinearMapAt ℂ q x))
      (E.outer.symmL ℂ q (E.outer.continuousLinearMapAt ℂ q y)) = _ at hu
    rw [E.outer.symmL_continuousLinearMapAt (hbase q),
      E.outer.symmL_continuousLinearMapAt (hbase q)] at hu
    exact hu
  have hdet (q : Completion.Ambient d) (x y : E.AmbientFiber q) :
      E.bundle.determinant q ![x,y] = modelDet (E.outer.continuousLinearMapAt ℂ q x)
        (E.outer.continuousLinearMapAt ℂ q y) := by
    have hd := hspec.2.2.2.2 q (E.outer.continuousLinearMapAt ℂ q x)
      (E.outer.continuousLinearMapAt ℂ q y)
    change E.bundle.determinant q ![E.outer.symmL ℂ q (E.outer.continuousLinearMapAt ℂ q x),
      E.outer.symmL ℂ q (E.outer.continuousLinearMapAt ℂ q y)] = _ at hd
    rw [E.outer.symmL_continuousLinearMapAt (hbase q),
      E.outer.symmL_continuousLinearMapAt (hbase q)] at hd
    exact hd
  constructor
  · intro f σ hf hσ q v
    have hf' := (hf q).mdifferentiableAt (by simp)
    have hs := hdiff σ hσ q
    have hprod : C (fun p => f p • σ p) = fun p => f p • C σ p := by
      funext p
      rw [hC (fun p => f p • σ p) p]
      change E.outer.continuousLinearMapAt ℂ p (f p • σ p) = f p • C σ p
      rw [hC σ p]
      exact (E.outer.continuousLinearMapAt ℂ p).map_smul (f p) (σ p)
    change E.outer.symmL ℂ q (mvfderiv (𝓡 4) (C (fun p => f p • σ p)) q v) = _
    rw [hprod, mvfderiv_complex_smul f (C σ) q hf' hs v]
    simp only [map_add, map_smul, hinv]
    rfl
  constructor
  · intro σ τ hσ hτ q v
    have hs := hdiff σ hσ q
    have ht := hdiff τ hτ q
    have heq : (fun p => inner ℂ (σ p) (τ p)) = fun p => inner ℂ (C σ p) (C τ p) := by
      funext p
      simpa only [hC] using hinner p (σ p) (τ p)
    rw [heq, mvfderiv_model_inner (C σ) (C τ) q hs ht v]
    rw [hinner q, hinner q, hder, hder, ← hC, ← hC]
  · intro σ τ hσ hτ q v
    have hs := hdiff σ hσ q
    have ht := hdiff τ hτ q
    have heq : (fun p => E.bundle.determinant p ![σ p, τ p]) =
        fun p => modelDet (C σ p) (C τ p) := by
      funext p
      simpa only [hC] using hdet p (σ p) (τ p)
    rw [heq, mvfderiv_model_det (C σ) (C τ) q hs ht v]
    rw [hdet q, hdet q, hder, hder, ← hC, ← hC]

run_cmd do let err ← IO.getStderr; err.putStrLn "B67_BOUNDARY:SU2_DRAFT:NOT_PASS"; err.flush

/-- The native connection retains the full all-section coordinate identity. -/
private theorem frameNativeConnection_flat :
    FlatAmbientFrameFormula.{u} G (frameNativeConnection.{u} G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro σ q v
  exact frameDerivative_coordinates.{u} G σ q v

/-- Every constant vector of the actual outer frame is parallel globally. -/
private theorem frameNativeConnection_outer_parallel (v : SU2Model)
    (q : Completion.Ambient d) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
    frameNativeConnection.{u} G (fun p => E.outer.symmL ℂ p v) q = 0 := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  letI := E.bundle.normedFiber
  letI := E.bundle.hermitianFiber
  letI := E.bundle.realNormedFiber
  letI := E.bundle.scalarTower
  letI := E.bundle.totalTopology
  letI := E.bundle.fiberBundle
  letI := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)
  letI := E.bundle.complexVectorBundle
  letI := E.bundle.realVectorBundle
  letI := E.bundle.smoothVectorBundle
  have hbase (p : Completion.Ambient d) : p ∈ E.outer.baseSet := by
    have h := (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1
    rw [h]
    exact Set.mem_univ p
  have hcoord : (fun p => (E.outer
      (⟨p, E.outer.symmL ℂ p v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) =
      (fun _ : Completion.Ambient d => v) := by
    funext p
    rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℂ E.outer (hbase p)]
    exact E.outer.continuousLinearMapAt_symmL (hbase p) v
  change ((E.outer.symmL ℂ q).restrictScalars ℝ).comp
    (mvfderiv (𝓡 4) (fun p => (E.outer
      (⟨p, E.outer.symmL ℂ p v⟩ : TotalSpace SU2Model E.AmbientFiber)).2) q) = 0
  rw [hcoord, mvfderiv_const]
  simp

run_cmd do let err ← IO.getStderr; err.putStrLn "B67_BOUNDARY:FLAT_PARALLEL_DRAFT:NOT_PASS"; err.flush

/-- All requirements use the original positive-width compact collars. -/
private theorem frameNativeConnection_framed :
    ASDCharacteristicNumbers.AmbientFramedReference
      (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G) (frameNativeConnection.{u} G) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
  have hspec := TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G
  refine ⟨frameNativeConnection_su2.{u} G, frameNativeConnection_smooth.{u} G,
    1, by norm_num, ?_, ?_⟩
  · intro p hp
    constructor
    · rw [hspec.2.1]
      exact Set.mem_univ _
    · intro v
      exact frameNativeConnection_outer_parallel.{u} G v _
  · intro p hp
    constructor
    · rw [hspec.2.2.1, hspec.2.1]
      exact Set.mem_univ _
    · intro v
      simpa only [hspec.2.2.1] using frameNativeConnection_outer_parallel.{u} G v
        (Completion.ambientCore d (globalInnerCollar d p))

run_cmd do let err ← IO.getStderr; err.putStrLn "B67_BOUNDARY:FRAMED_DRAFT:NOT_PASS"; err.flush

theorem ambientFlatReferenceExists : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), ∃ B : ASDReference.AmbientConnection (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G), ASDCharacteristicNumbers.AmbientFramedReference (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G) B ∧ FlatAmbientFrameFormula.{u} G B := by
  intro K d G
  exact ⟨frameNativeConnection.{u} G, frameNativeConnection_framed.{u} G,
    frameNativeConnection_flat.{u} G⟩

def ambientFlatReference : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), ASDReference.AmbientConnection (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G) := by
  intro K d G
  exact Classical.choose (ambientFlatReferenceExists.{u} G)

theorem ambientFlatReference_spec : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), ASDCharacteristicNumbers.AmbientFramedReference (TrivialFramedSU2Bundle.trivialFramedBundle.{u} G) (ambientFlatReference.{u} G) ∧ FlatAmbientFrameFormula.{u} G (ambientFlatReference.{u} G) := by
  intro K d G
  exact Classical.choose_spec (ambientFlatReferenceExists.{u} G)

theorem ambientFlatReference_full_value : ∀ {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d), ambientFlatReference.{u} G = Classical.choose (ambientFlatReferenceExists.{u} G) := by
  intro K d G
  rfl

run_cmd do let err ← IO.getStderr; err.putStrLn "B67_BOUNDARY:PUBLIC_WHOLE_DATA_DRAFT:NOT_PASS"; err.flush

run_cmd do let err ← IO.getStderr; err.putStrLn "B67_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.TrivialAmbientFramedReference
