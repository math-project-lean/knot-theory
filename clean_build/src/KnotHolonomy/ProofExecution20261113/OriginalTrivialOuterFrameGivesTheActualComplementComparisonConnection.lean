import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates
import KnotHolonomy.ProofExecution20261113.LocalTangentCalculus
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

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
open KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementComparisonConnection

universe u

theorem trivial_outer_frame_gives_the_actual_complement_comparison_connection :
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
    ∃ B : E.SmoothConnection,
      (∀ (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) (w : TangentSpace (𝓡 4) q),
        B.val σ q w = E.outer.symmL ℂ q.val (mvfderiv (𝓡 4) (Co σ) q w)) ∧
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => B.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q)) := by
  intro K d G
  let E := TrivialFramedSU2Bundle.trivialFramedBundle.{u} G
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
  let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
    (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  let V (q : ASDGeometry.Complement G) : SU2Model →L[ℝ] E.Fiber q :=
    (E.outer.symmL ℂ q.val).restrictScalars ℝ
  obtain ⟨hSmooth, hDiff, hCV, hVC⟩ :=
    trivial_outer_frame_gives_the_actual_complement_section_coordinates.{u} G
  have hleft (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) :
      V q (Co σ q) = σ q := hVC q (σ q)
  have hinj (q : ASDGeometry.Complement G) : Function.Injective (V q) := by
    intro v w hvw
    exact (hCV q v).symm.trans ((congrArg
      (fun e : E.Fiber q => (E.outer (⟨q.val, e⟩ : TotalSpace SU2Model E.AmbientFiber)).2)
      hvw).trans (hCV q w))
  have hsum (σ τ : ∀ p, E.Fiber p) : Co (σ + τ) = Co σ + Co τ := by
    funext q
    apply hinj q
    rw [hleft]
    change σ q + τ q = V q (Co σ q + Co τ q)
    rw [map_add, hleft, hleft]
  have hprod (g : ASDGeometry.Complement G → ℝ) (σ : ∀ p, E.Fiber p) :
      Co (g • σ) = g • Co σ := by
    funext q
    apply hinj q
    rw [hleft]
    change g q • σ q = V q (g q • Co σ q)
    rw [map_smul, hleft]
  let D (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) :
      TangentSpace (𝓡 4) q →L[ℝ] E.Fiber q :=
    (V q).comp (mvfderiv (𝓡 4) (Co σ) q)
  have hDC (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
      (q : ASDGeometry.Complement G) :
      Co (fun y => D σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q) :=
    hCV q _
  have hD : IsCovariantDerivativeOn SU2Model D Set.univ := by
    constructor
    · intro σ τ q hσ hτ _
      apply ContinuousLinearMap.ext
      intro w
      change V q (mvfderiv (𝓡 4) (Co (σ + τ)) q w) =
        V q (mvfderiv (𝓡 4) (Co σ) q w) + V q (mvfderiv (𝓡 4) (Co τ) q w)
      rw [hsum, mvfderiv_add ((hDiff σ q).mp hσ) ((hDiff τ q).mp hτ),
        add_apply, map_add]
    · intro σ g q hσ hg _
      apply ContinuousLinearMap.ext
      intro w
      change V q (mvfderiv (𝓡 4) (Co (g • σ)) q w) =
        g q • V q (mvfderiv (𝓡 4) (Co σ) q w) + mvfderiv (𝓡 4) g q w • σ q
      rw [hprod, mvfderiv_smul hg ((hDiff σ q).mp hσ), add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply,
        map_add, map_smul, map_smul, hleft]
  let A : E.NativeConnection := ⟨D, hD⟩
  have hA : CovariantDerivative.ContMDiffCovariantDerivative A ∞ := by
    constructor
    constructor
    intro σ hσ
    have hσ' : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, σ x⟩ : TotalSpace SU2Model E.Fiber)) := by
      simpa [contMDiffOn_univ] using hσ
    have hF : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co σ) :=
      fun x => (hSmooth σ x).mp (hσ' x)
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
    have hzcoord : Co z = (fun x => mvfderiv (𝓡 4) (Co σ) x (X x)) := funext (hDC σ X)
    have hz : ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (⟨x, z x⟩ : TotalSpace SU2Model E.Fiber)) q := by
      apply (hSmooth z q).mpr
      change ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co z) q
      rw [hzcoord]
      exact hder.contMDiffAt.comp q hX
    have hcoord := (ef.contMDiffAt_section_iff (IB := 𝓡 4) hqf).mp hz
    apply hcoord.congr_of_eventuallyEq
    filter_upwards [ef.open_baseSet.mem_nhds hqf] with x hx
    exact Trivialization.continuousLinearMapAt_apply_of_mem ℝ ef hx (z x)
  let B : E.SmoothConnection := ⟨A, hA⟩
  exact ⟨B, fun _ _ _ => rfl, hDC⟩

end KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementComparisonConnection
