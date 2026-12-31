import KnotHolonomy.ProofExecution20261113.OriginalAmbientFlatReferenceRestrictsToTheActualFlatComplementConnection
import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates
import KnotHolonomy.ProofExecution20261113.OriginalTrivialNormalResidueHasItsActualGlobalGenerator
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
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

namespace KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualComplementDiagonalConnection

universe u

theorem global_generator_supplies_the_actual_complement_diagonal_connection :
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
      ∃ A : E.SmoothConnection,
        (∀ σ q v, A.val σ q v = B.val.val σ q v + a q v • (show E.Fiber q from H q.val (σ q))) ∧
        (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
            (q : ASDGeometry.Complement G),
          Co (fun y => A.val σ y (X y)) q =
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
  let _ := E.fiberBundle
  let _ := E.realVectorBundle
  let _ := E.complexVectorBundle
  let f : ContMDiffMap (𝓡 4) (𝓡 4) (ASDGeometry.Complement G) (Completion.Ambient d) ∞ :=
    ⟨Subtype.val, contMDiff_subtype_val⟩
  let _ : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    ContMDiffVectorBundle.pullback SU2Model E.AmbientFiber (𝓡 4) f
  obtain ⟨B, hB, hfield, hflat, hres⟩ :=
    OriginalAmbientFlatReferenceRestrictsToTheActualFlatComplementConnection.ambient_flat_reference_restricts_to_the_actual_flat_complement_connection.{u} G
  have hgen := OriginalTrivialNormalResidueHasItsActualGlobalGenerator.trivial_normal_residue_has_its_actual_global_generator.{u} G U hU
  let V (q : ASDGeometry.Complement G) : SU2Model →L[ℝ] E.Fiber q :=
    (E.outer.symmL ℂ q.val).restrictScalars ℝ
  obtain ⟨hSmooth, _hDiff, hCV, hVC⟩ :=
    OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates.trivial_outer_frame_gives_the_actual_complement_section_coordinates.{u} G
  have hleft (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) :
      V q (Co σ q) = σ q := hVC q (σ q)
  have hinj (q : ASDGeometry.Complement G) : Function.Injective (V q) := by
    intro v w hvw
    exact (hCV q v).symm.trans ((congrArg
      (fun e : E.Fiber q => (E.outer (⟨q.val, e⟩ : TotalSpace SU2Model E.AmbientFiber)).2)
      hvw).trans (hCV q w))
  let W (q : ASDGeometry.Complement G) (x : E.Fiber q) : E.Fiber q := H q.val x
  have hadd (q : ASDGeometry.Complement G) (x y : E.Fiber q) :
      W q (x + y) = W q x + W q y := hgen.2.2.2.2.1 q.val x y
  have hmul (q : ASDGeometry.Complement G) (z : ℂ) (x : E.Fiber q) :
      W q (z • x) = z • W q x := hgen.2.2.2.2.2.1 q.val z x
  have hreal (q : ASDGeometry.Complement G) (r : ℝ) (v : E.Fiber q) :
      W q (r • v) = r • W q v := by
    rw [← IsScalarTower.algebraMap_smul ℂ r v, hmul, IsScalarTower.algebraMap_smul]
  let D (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) :
      TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q :=
    B.val.val σ q + (a q).smulRight (W q (σ q))
  have hD : IsCovariantDerivativeOn SU2Model D Set.univ := by
    constructor
    · intro σ τ q hσ hτ hq
      apply ContinuousLinearMap.ext
      intro v
      change B.val.val (σ + τ) q v + a q v • W q (σ q + τ q) =
        (B.val.val σ q v + a q v • W q (σ q)) + (B.val.val τ q v + a q v • W q (τ q))
      rw [B.val.val.isCovariantDerivativeOnUniv.add hσ hτ hq, add_apply,
        hadd, smul_add, add_add_add_comm]
    · intro σ g q hσ hg hq
      apply ContinuousLinearMap.ext
      intro v
      change B.val.val (g • σ) q v + a q v • W q (g q • σ q) =
        g q • (B.val.val σ q v + a q v • W q (σ q)) + mvfderiv (𝓡 4) g q v • σ q
      rw [B.val.val.isCovariantDerivativeOnUniv.leibniz hσ hg hq, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        hreal, smul_comm (a q v) (g q), smul_add, add_right_comm]
  let A : E.NativeConnection := ⟨D, hD⟩
  have hDC (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G) :
      Co (fun y => D σ y (X y)) q =
        mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q) := by
    apply hinj q
    let dσ := mvfderiv (𝓡 4) (Co σ) q (X q)
    let jσ : SU2Model := J (Co σ q)
    let r := a q (X q)
    refine (hleft (fun y => D σ y (X y)) q).trans ?_
    calc
      D σ q (X q) = V q dσ + r • W q (σ q) :=
        congrArg (fun b : E.Fiber q => b + r • W q (σ q)) (hB σ q (X q))
      _ = V q dσ + V q (r • jσ) :=
        congrArg (fun b : E.Fiber q => V q dσ + b) ((V q).map_smul r jσ).symm
      _ = V q (dσ + r • jσ) := ((V q).map_add dσ (r • jσ)).symm
  let P : SU2Model →L[ℂ] SU2Model :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  let L : SU2Model →L[ℂ] SU2Model :=
    Complex.I • ((2 : ℂ) • P - ContinuousLinearMap.id ℂ SU2Model)
  have hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞ := by
    constructor
    constructor
    intro σ hσ
    have hσ' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) := by
      simpa [contMDiffOn_univ] using hσ
    have hF : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co σ) :=
      fun x => (hSmooth σ x).mp (hσ' x)
    have hJ : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (fun x => J (Co σ x)) :=
      (L.restrictScalars ℝ).contDiff.comp_contMDiff hF
    have hder : ContMDiff (𝓡 4).tangent 𝓘(ℝ, SU2Model) ∞
        (fun z : TangentBundle (𝓡 4) (ASDGeometry.Complement G) =>
          mvfderiv (𝓡 4) (Co σ) z.proj z.2) := by
      simpa only [Set.preimage_univ, contMDiffOn_univ] using
        LocalTangentCalculus.local_mvfderiv_evaluation_contMDiffOn
          Set.univ isOpen_univ (Co σ) hF.contMDiffOn
    intro q _
    apply ContMDiffAt.contMDiffWithinAt
    rw [Bundle.contMDiffAt_section]
    change ContMDiffAt (𝓡 4) 𝓘(ℝ, Model 4 →L[ℝ] SU2Model) ∞
      (fun x => ContinuousLinearMap.inCoordinates (Model 4) (TangentSpace (𝓡 4))
        SU2Model E.Fiber q x q x (D σ x)) q
    apply KnotHolonomy.Dots.Development.GaugeGeometry.contMDiffAt_clm_apply_iff.mpr
    intro w
    let et := trivializationAt (Model 4) (TangentSpace (𝓡 4) (M := ASDGeometry.Complement G)) q
    let ef := trivializationAt SU2Model E.Fiber q
    have hqt : q ∈ et.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ q
    have hqf : q ∈ ef.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ q
    have he : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ, Model 4)) (𝓡 4).tangent ∞
        et.toOpenPartialHomeomorph.symm (q, w) :=
      (et.contMDiffOn_symm (IB := 𝓡 4) (n := ∞)).contMDiffAt
        (et.open_target.mem_nhds (et.mem_target.mpr hqt))
    have hframe := he.comp q (contMDiffAt_id.prodMk (contMDiffAt_const (c := w)))
    let X := fun x => et.symmL ℝ x w
    have hX : ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q := by
      apply hframe.congr_of_eventuallyEq
      filter_upwards [et.open_baseSet.mem_nhds hqt] with x hx
      dsimp only [X]
      rw [et.symmL_apply hx]
      simpa only [Function.comp_apply, id_eq] using et.mk_symm hx w
    let z := fun x => D σ x (X x)
    have hzcoord : Co z = (fun x => mvfderiv (𝓡 4) (Co σ) x (X x) +
        a x (X x) • J (Co σ x)) := funext (hDC σ X)
    have hz : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, z x⟩ : TotalSpace SU2Model E.Fiber)) q := by
      apply (hSmooth z q).mpr
      change ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co z) q
      rw [hzcoord]
      exact (hder.contMDiffAt.comp q hX).add ((ha X q hX).smul (hJ q))
    have hcoord := (ef.contMDiffAt_section_iff (IB := 𝓡 4) hqf).mp hz
    apply hcoord.congr_of_eventuallyEq
    filter_upwards [ef.open_baseSet.mem_nhds hqf] with x hx
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ ef hx (z x)
  exact ⟨B, hB, hfield, hflat, hres, ⟨A, hA⟩, fun _ _ _ => rfl, hDC⟩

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
      ∃ A : E.SmoothConnection,
        (∀ σ q v, A.val σ q v = B.val.val σ q v + a q v • (show E.Fiber q from H q.val (σ q))) ∧
        (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
            (q : ASDGeometry.Complement G),
          Co (fun y => A.val σ y (X y)) q =
            mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) := global_generator_supplies_the_actual_complement_diagonal_connection.{u}

end KnotHolonomy.ProofExecution20261113.OriginalGlobalGeneratorSuppliesTheActualComplementDiagonalConnection
