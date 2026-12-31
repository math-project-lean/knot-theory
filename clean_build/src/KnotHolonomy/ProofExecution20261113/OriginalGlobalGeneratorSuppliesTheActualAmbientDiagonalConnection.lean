import KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator
import KnotHolonomy.ProofExecution20261113.TrivialAmbientFramedReference
import Mathlib.Geometry.Manifold.Algebra.SMul

noncomputable section
open Set Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff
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

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualAmbientDiagonalConnection

universe u

theorem global_generator_supplies_the_actual_ambient_diagonal_connection :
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
    let _R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∃ A : ASDReference.AmbientConnection E,
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
    (∀ σ q v, A σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) := by
  intro K d G E C J H U hU _R b hb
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
  have hgen := OriginalTrivialNormalResidueHasItsActualGlobalGenerator.trivial_normal_residue_has_its_actual_global_generator.{u} G U hU
  have hCH : ∀ q v, C q (H q v) = J (C q v) := hgen.2.2.2.1
  have hbase (q : Completion.Ambient d) : q ∈ E.outer.baseSet := by
    have hu : E.outer.baseSet = Set.univ :=
      (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.1
    rw [hu]
    exact Set.mem_univ q
  have hC (q : Completion.Ambient d) (v w : E.AmbientFiber q) (r : ℝ) :
      C q (v + r • w) = C q v + r • C q w := by
    have hc (y : E.AmbientFiber q) : C q y = E.outer.continuousLinearMapAt ℝ q y :=
      (Trivialization.continuousLinearMapAt_apply_of_mem ℝ E.outer (hbase q) y).symm
    rw [hc, map_add, map_smul, hc, hc]
  let B : ASDReference.AmbientConnection E :=
    TrivialAmbientFramedReference.ambientFlatReference.{u} G
  have hB (σ : ∀ p, E.AmbientFiber p) (q : Completion.Ambient d)
      (v : TangentSpace (𝓡 4) q) :
      C q (B σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v :=
    (TrivialAmbientFramedReference.ambientFlatReference_spec.{u} G).2 σ q v

  have hadd : ∀ q v w, H q (v + w) = H q v + H q w := hgen.2.2.2.2.1
  have hmul : ∀ q (z : ℂ) v, H q (z • v) = z • H q v := hgen.2.2.2.2.2.1
  have hreal (q : Completion.Ambient d) (r : ℝ) (v : E.AmbientFiber q) :
      H q (r • v) = r • H q v := by
    rw [← IsScalarTower.algebraMap_smul ℂ r v, hmul, IsScalarTower.algebraMap_smul]
  let D (σ : ∀ p, E.AmbientFiber p) (q : Completion.Ambient d) :
      TangentSpace (𝓡 4) q →L[ℝ] E.AmbientFiber q :=
    B σ q + (b q).smulRight (H q (σ q))
  have hD : IsCovariantDerivativeOn SU2Model D Set.univ := by
    constructor
    · intro σ τ q hσ hτ hq
      apply ContinuousLinearMap.ext
      intro v
      change B (σ + τ) q v + b q v • H q (σ q + τ q) =
        (B σ q v + b q v • H q (σ q)) + (B τ q v + b q v • H q (τ q))
      rw [B.isCovariantDerivativeOnUniv.add hσ hτ hq, add_apply,
        hadd, smul_add, add_add_add_comm]
    · intro σ g q hσ hg hq
      apply ContinuousLinearMap.ext
      intro v
      change B (g • σ) q v + b q v • H q (g q • σ q) =
        g q • (B σ q v + b q v • H q (σ q)) + mvfderiv (𝓡 4) g q v • σ q
      rw [B.isCovariantDerivativeOnUniv.leibniz hσ hg hq, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        hreal, smul_comm (b q v) (g q), smul_add, add_right_comm]
  let A : ASDReference.AmbientConnection E := ⟨D, hD⟩
  have hDC (σ : ∀ p, E.AmbientFiber p) (q : Completion.Ambient d)
      (v : TangentSpace (𝓡 4) q) :
      C q (D σ q v) = mvfderiv (𝓡 4) (fun p => C p (σ p)) q v +
        b q v • J (C q (σ q)) := by
    change C q (B σ q v + b q v • H q (σ q)) = _
    rw [hC, hB, hCH]
  let P : SU2Model →L[ℂ] SU2Model :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  let L : SU2Model →L[ℂ] SU2Model :=
    Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ SU2Model)
  have hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞ := by
    constructor
    constructor
    intro σ hσ
    let _ := FiberBundle.chartedSpace (B := Completion.Ambient d) (HB := Model 4)
      (F := SU2Model) (E := E.AmbientFiber)
    let _ : TopologicalSpace (TotalSpace (Model 4 →L[ℝ] SU2Model)
        (fun x : Completion.Ambient d => TangentSpace (𝓡 4) x →L[ℝ] E.AmbientFiber x)) :=
      Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (σ := RingHom.id ℝ)
        (Model 4) (TangentSpace (𝓡 4)) SU2Model E.AmbientFiber
    have hσ' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.AmbientFiber)) := by
      simpa [contMDiffOn_univ] using hσ
    let F := fun x => C x (σ x)
    have hF : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ F :=
      fun x => (E.outer.contMDiffAt_section_iff (IB := 𝓡 4) (hbase x)).mp (hσ' x)
    have hJ : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun x => J (F x)) :=
      (L.restrictScalars ℝ).contDiff.comp_contMDiff hF
    have hder : ContMDiff (𝓡 4).tangent 𝓘(ℝ, SU2Model) ∞
        (fun z : TangentBundle (𝓡 4) (Completion.Ambient d) =>
          mvfderiv (𝓡 4) F z.proj z.2) := by
      simpa only [Set.preimage_univ, contMDiffOn_univ] using
        LocalTangentCalculus.local_mvfderiv_evaluation_contMDiffOn
          Set.univ isOpen_univ F hF.contMDiffOn
    intro q _
    apply ContMDiffAt.contMDiffWithinAt
    rw [Bundle.contMDiffAt_section]
    change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model) ∞
      (fun x => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4))
        SU2Model E.AmbientFiber q x q x (D σ x)) q
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro w
    let et := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := Completion.Ambient d)) q
    let ef := trivializationAt SU2Model E.AmbientFiber q
    have hqt : q ∈ et.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ q
    have hqf : q ∈ ef.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ q
    have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Model 4)) (𝓡 4).tangent ∞
        et.toOpenPartialHomeomorph.symm (q, w) :=
      (et.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
        (et.open_target.mem_nhds (et.mem_target.mpr hqt))
    have hframe := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
    let X := fun x => et.symmL ℝ x w
    have hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q := by
      apply hframe.congr_of_eventuallyEq
      filter_upwards [et.open_baseSet.mem_nhds hqt] with x hx
      dsimp only [X]
      rw [et.symmL_apply hx]
      simpa only [Function.comp_apply, id_eq] using et.mk_symm hx w
    let z := fun x => D σ x (X x)

    have hzcoord : (fun x => C x (z x)) =
        (fun x => mvfderiv (𝓡 4) F x (X x) + b x (X x) • J (F x)) :=
      funext fun x => hDC σ x (X x)
    have hz : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, z x⟩ : TotalSpace SU2Model E.AmbientFiber)) q := by
      apply (E.outer.contMDiffAt_section_iff (IB := 𝓡 4) (hbase q)).mpr
      change ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun x => C x (z x)) q
      rw [hzcoord]
      exact (hder.contMDiffAt.comp q hX).add ((hb X q hX).smul (hJ q))
    have hcoord := (ef.contMDiffAt_section_iff (IB := 𝓡 4) hqf).mp hz
    apply hcoord.congr_of_eventuallyEq
    filter_upwards [ef.open_baseSet.mem_nhds hqf] with x hx
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ ef hx (z x)
  exact ⟨A, hA, fun _ _ _ => rfl⟩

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
    let _R := TrivialNormalReduction.trivialNormalReduction.{u} G U hU
    ∀ (b : ∀ q : Completion.Ambient d, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
    (∀ (X : ∀ p : Completion.Ambient d, TangentSpace (𝓡 4) p) q,
      ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun p => (⟨p, X p⟩ : TangentBundle (𝓡 4) (Completion.Ambient d))) q →
      ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun p => b p (X p)) q) →
    ∃ A : ASDReference.AmbientConnection E,
    CovariantDerivative.ContMDiffCovariantDerivative A ∞ ∧
    (∀ σ q v, A σ q v = TrivialAmbientFramedReference.ambientFlatReference.{u} G σ q v +
      b q v • H q (σ q)) := global_generator_supplies_the_actual_ambient_diagonal_connection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualAmbientDiagonalConnection
