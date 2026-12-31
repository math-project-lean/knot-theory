import KnotHolonomy.FullContracts20261013.ASDReference
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
import KnotHolonomy.ProofExecution20261113.OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 15000
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 1200000

open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDGeometry

open OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
open OriginalTrivialOuterFrameGivesTheActualComplementSectionCoordinates

namespace KnotHolonomy.ProofExecution20261113.OriginalBothEndSectionsDifferentiateInTheActualOuterFrame

universe u

variable {K : Representative} {d : ImmersedDisk K}

/-- Off the surface the end map lifts locally into the open complement.
The fallback point makes the lift total and has no effect on its germ. -/
private theorem localEndLift (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    letI := G.ambientCharts
    let f := openEndMap (d := d) side
    let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
    ∃ L : UnitS3 × Completion.PositiveTime → ASDGeometry.Complement G,
      L p = endPoint G side p hp ∧
      ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ L p ∧
      (inc ∘ L) =ᶠ[𝓝 p] f ∧
      ∀ᶠ y in 𝓝 p, ∃ hy : f y ∉ range (Completion.surfaceMap d),
        L y = endPoint G side y hy := by
  classical
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let f := openEndMap (d := d) side
  let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
  let q := endPoint G side p hp
  have hi : IsImmersion Completion.ambientEndModel (𝓡 4) ∞ f := by
    cases side
    · exact G.innerOpenEnd_immersion
    · exact G.outerOpenEnd_immersion
  have ho : IsOpen (f ⁻¹' (range (Completion.surfaceMap d))ᶜ) :=
    G.surfaceClosed.isOpen_compl.preimage hi.contMDiff.continuous
  have hoff : ∀ᶠ y in 𝓝 p, f y ∉ range (Completion.surfaceMap d) :=
    ho.mem_nhds hp
  let L : UnitS3 × Completion.PositiveTime → ASDGeometry.Complement G := fun y =>
    if hy : f y ∉ range (Completion.surfaceMap d) then endPoint G side y hy else q
  have hl : ∀ᶠ y in 𝓝 p, ∃ hy : f y ∉ range (Completion.surfaceMap d),
      L y = endPoint G side y hy := by
    filter_upwards [hoff] with y hy
    exact ⟨hy, dite_eq_left hy⟩
  have he : (inc ∘ L) =ᶠ[𝓝 p] f := by
    filter_upwards [hl] with y hy
    obtain ⟨h, eh⟩ := hy
    exact congrArg inc eh
  refine ⟨L, dite_eq_left hp, ?_, he, hl⟩
  apply (ContMDiffAt.subtypeVal_comp_iff G.complementOpen L p).mp
  exact (hi.isImmersionAt p).contMDiffAt.congr_of_eventuallyEq he

/-- In the induced complement charts the derivative of inclusion is the
identity. Compare both differentials in the ambient model before applying
the inverse that occurs in the definition of endVector. -/
private theorem localEndLiftDerivative (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (L : UnitS3 × Completion.PositiveTime → ASDGeometry.Complement G) :
    letI := G.ambientCharts
    let inc := (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d)
    ContMDiffAt Completion.ambientEndModel (𝓡 4) ∞ L p →
    (inc ∘ L) =ᶠ[𝓝 p] openEndMap (d := d) side →
    ∀ v : TangentSpace Completion.ambientEndModel p,
      (mfderiv Completion.ambientEndModel (𝓡 4) L p v : Model 4) =
        endVector G side p hp v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro inc hL he v
  let f := openEndMap (d := d) side
  have hinc : MDifferentiableAt (𝓡 4) (𝓡 4) inc (L p) :=
    (contMDiff_subtype_val (I := 𝓡 4) (n := ∞) (U := G.complementOpen)).mdifferentiableAt
      (x := L p) (by simp)
  have hc : mfderiv Completion.ambientEndModel (𝓡 4) (inc ∘ L) p =
      mfderiv Completion.ambientEndModel (𝓡 4) f p :=
    he.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓡 4)
  rw [mfderiv_comp p hinc (hL.mdifferentiableAt (by simp))] at hc
  have ha : mfderiv (𝓡 4) (𝓡 4) inc (L p) = ContinuousLinearMap.id ℝ (Model 4) :=
    original_complement_inclusion_derivative_is_identity G (L p)
  rw [ha] at hc
  calc
    (mfderiv Completion.ambientEndModel (𝓡 4) L p v : Model 4) =
        mfderiv Completion.ambientEndModel (𝓡 4) f p v :=
      congrArg (fun A => A v) hc
    _ = endVector G side p hp v :=
      (original_complement_inclusion_inverse_is_identity G (endPoint G side p hp)
        (mfderiv Completion.ambientEndModel (𝓡 4) f p v)).symm

/-- Transfer the ordinary chain rule along the germ, keeping the actual
point in the complement as the evaluation point of the outer derivative. -/
private theorem localEndRead (G : Completion.Geometry d) (side : Bool)
    (p : UnitS3 × Completion.PositiveTime)
    (hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d))
    (c : ASDGeometry.Complement G → SU2Model)
    (s : UnitS3 × Completion.PositiveTime → SU2Model) :
    letI := G.ambientCharts
    let q := endPoint G side p hp
    ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ c q →
    (∀ (y : UnitS3 × Completion.PositiveTime)
        (hy : openEndMap (d := d) side y ∉ range (Completion.surfaceMap d)),
        s y = c (endPoint G side y hy)) →
    s p = c q ∧
    ContMDiffAt Completion.ambientEndModel 𝓘(ℝ, SU2Model) ∞ s p ∧
    ∀ v : TangentSpace Completion.ambientEndModel p,
      mvfderiv Completion.ambientEndModel s p v =
        mvfderiv (𝓡 4) c q (endVector G side p hp v) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro q hc hs
  obtain ⟨L, hq, hL, he, hg⟩ := localEndLift G side p hp
  have hread : s =ᶠ[𝓝 p] c ∘ L := by
    filter_upwards [hg] with y hy
    obtain ⟨h, e⟩ := hy
    exact (hs y h).trans (congrArg c e.symm)
  have hcL : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ c (L p) := by
    rw [hq]
    exact hc
  refine ⟨hs p hp, (hcL.comp p hL).congr_of_eventuallyEq hread, ?_⟩
  intro v
  have hd : mvfderiv Completion.ambientEndModel s p v =
      mvfderiv Completion.ambientEndModel (c ∘ L) p v := by
    unfold mvfderiv
    rw [hread.mfderiv_eq (I := Completion.ambientEndModel) (I' := 𝓘(ℝ, SU2Model))]
    rfl
  rw [hd, mvfderiv_comp_apply_of_eq p (hc.mdifferentiableAt (by simp))
    (hL.mdifferentiableAt (by simp)) hq v]
  exact congrArg (mvfderiv (𝓡 4) c q) (localEndLiftDerivative G side p hp L hL he v)

/-- Both end framings give the same section coordinates and the same
differential in the prescribed outward product variable. -/
theorem bothEndSections :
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
    E.inner = E.outer ∧
    (∀ (side : Bool) (q : ASDGeometry.Complement G) (w : E.Fiber q),
      ASDReference.endCoefficient E side q w =
        (E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2) ∧
    ∀ (side : Bool) (σ : ASDConfiguration.Section E),
    ASDConfiguration.SmoothSection E σ →
    ∀ (p : UnitS3 × Completion.PositiveTime), 1 < p.2.val →
    ∀ hp : openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
      let q := endPoint G side p hp
      ASDReference.endSection E side σ p = Co σ q ∧
      ContMDiffAt Completion.ambientEndModel 𝓘(ℝ, SU2Model) ∞
        (ASDReference.endSection E side σ) p ∧
      ∀ v : TangentSpace Completion.ambientEndModel p,
        mvfderiv Completion.ambientEndModel (ASDReference.endSection E side σ) p v =
          mvfderiv (𝓡 4) (Co σ) q (endVector G side p hp v) := by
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
  let Co := fun (σ : ∀ p, E.Fiber p) (q : ASDGeometry.Complement G) =>
    (E.outer (⟨q.val, σ q⟩ : TotalSpace SU2Model E.AmbientFiber)).2
  have hframe : E.inner = E.outer :=
    (TrivialFramedSU2Bundle.trivialFramedBundle_spec.{u} G).2.2.1
  have hcoeff (side : Bool) (q : ASDGeometry.Complement G) (w : E.Fiber q) :
      ASDReference.endCoefficient E side q w =
        (E.outer (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 := by
    cases side
    · change (E.inner (⟨q.val, w⟩ : TotalSpace SU2Model E.AmbientFiber)).2 = _
      rw [hframe]
    · rfl
  refine ⟨hframe, hcoeff, ?_⟩
  intro side σ hσ p _ht hp
  have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞ (Co σ) (endPoint G side p hp) :=
    ((trivial_outer_frame_gives_the_actual_complement_section_coordinates.{u} G).1
      σ (endPoint G side p hp)).mp (hσ (endPoint G side p hp))
  refine localEndRead G side p hp (Co σ) (ASDReference.endSection E side σ) hc ?_
  intro y hy
  unfold ASDReference.endSection
  rw [dite_eq_left hy]
  exact hcoeff side _ _

end KnotHolonomy.ProofExecution20261113.OriginalBothEndSectionsDifferentiateInTheActualOuterFrame
