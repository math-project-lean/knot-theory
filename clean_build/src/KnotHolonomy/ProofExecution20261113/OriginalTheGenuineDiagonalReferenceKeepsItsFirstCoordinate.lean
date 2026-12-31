import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates
import KnotHolonomy.FullContracts20261013.ASDConfiguration

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 42000000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDGeometry
open OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalTheGenuineDiagonalReferenceKeepsItsFirstCoordinate

universe u

theorem the_genuine_diagonal_reference_keeps_its_first_coordinate :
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
    let J := fun v : SU2Model => Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => A.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) →
    ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        A.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (A.val.val s q v) := by
  intro K d G E Co J p₀ A a hA s hs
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
  obtain ⟨hSmooth, _hDiff, hRead, hBack⟩ :=
    trivial_outer_frame_gives_the_actual_complement_section_coordinates.{u} G
  let D : SU2Model →L[ℂ] SU2Model :=
    (EuclideanSpace.proj 0 : SU2Model →L[ℂ] ℂ).smulRight
      (EuclideanSpace.basisFun (Fin 2) ℂ 0)
  let L : SU2Model →L[ℝ] SU2Model := D.restrictScalars ℝ
  have hJ (z : SU2Model) : L (J z) = J (L z) := by
    change D (Complex.I • ((2 : ℂ) • D z - z)) =
      Complex.I • ((2 : ℂ) • D (D z) - D z)
    rw [map_smul, map_sub, map_smul]
  let t : ASDConfiguration.Section E := fun p => p₀ p.val (s p)
  have ht : Co t = L ∘ Co s := by
    funext q
    exact hRead q (L (Co s q))
  have hcs : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co s) :=
    fun q => (hSmooth s q).mp (hs q)
  constructor
  · change ASDConfiguration.SmoothSection E t
    have hct : ContMDiff (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co t) := by
      rw [ht]
      exact L.contDiff.contMDiff.comp hcs
    exact fun q => (hSmooth t q).mpr (hct q)
  intro q v
  have hL : MDifferentiableAt 𝓘(ℝ, SU2Model) 𝓘(ℝ, SU2Model) L (Co s q) :=
    L.differentiableAt.mdifferentiableAt
  have hd : mvfderiv (𝓡 4) (Co t) q =
      L.comp (mvfderiv (𝓡 4) (Co s) q) := by
    rw [ht, mvfderiv_comp q hL (hcs.mdifferentiable (by simp) q),
      mvfderiv_eq_fderiv, L.fderiv]
    rfl
  let X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p := fun _ => v
  have hcoord : Co (fun y => A.val.val t y (X y)) q =
      L (Co (fun y => A.val.val s y (X y)) q) := by
    rw [hA t X q, hA s X q, hd, ht, ContinuousLinearMap.comp_apply,
      Function.comp_apply, map_add, map_smul, hJ]
  calc
    A.val.val t q v =
        E.outer.symmL ℂ q.val (Co (fun y => A.val.val t y (X y)) q) :=
      (hBack q (A.val.val t q v)).symm
    _ = p₀ q.val (A.val.val s q v) :=
      congrArg (E.outer.symmL ℂ q.val) hcoord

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
    let J := fun v : SU2Model => Complex.I • ((2 : ℂ) • (v 0 • EuclideanSpace.basisFun (Fin 2) ℂ 0) - v)
    let p₀ := fun (q : Completion.Ambient d) (w : E.AmbientFiber q) =>
      E.outer.symmL ℂ q
        (((E.outer (⟨q, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 0) •
          EuclideanSpace.basisFun (Fin 2) ℂ 0)
    ∀ (A : ASDConfiguration.SmoothSU2Connection E)
      (a : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q →L[ℝ] ℝ),
      (∀ (σ : ∀ p, E.Fiber p) (X : ∀ p : ASDGeometry.Complement G, TangentSpace (𝓡 4) p)
          (q : ASDGeometry.Complement G),
        Co (fun y => A.val.val σ y (X y)) q = mvfderiv (𝓡 4) (Co σ) q (X q) + a q (X q) • J (Co σ q)) →
    ∀ s : ASDConfiguration.Section E, ASDConfiguration.SmoothSection E s →
      ASDConfiguration.SmoothSection E (fun p => p₀ p.val (s p)) ∧
      ∀ (q : ASDGeometry.Complement G) (v : TangentSpace (𝓡 4) q),
        A.val.val (fun p => p₀ p.val (s p)) q v = p₀ q.val (A.val.val s q v) := the_genuine_diagonal_reference_keeps_its_first_coordinate.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheGenuineDiagonalReferenceKeepsItsFirstCoordinate
