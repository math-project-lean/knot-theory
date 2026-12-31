import KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

noncomputable section
open Set Filter Bundle Manifold
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open scoped _root_.Topology Manifold ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalAdjointCorrectionKeepsItsActualFlatTailCurvature

universe u

def ExpectedOriginalAdjointCorrectionKeepsItsActualFlatTailCurvature : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega),
    let G := S.completion
    let E := S.bundle
    let Aref := S.reference.val.val
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDAdjoint.CovariantTensor E 1)
      (A : ASDConfiguration.SmoothSU2Connection E)
      (Fref B : ASDClosedGraph.TwoForm E),
      A.val.val = ASDAdjoint.addToConnection E Aref a →
      ASDClosedGraph.CurvatureRepresents E Aref Fref →
      ASDClosedGraph.CurvatureRepresents E A.val.val B →
      (∀ q : ASDGeometry.Complement G, (∀ᶠ p in 𝓝 q, a p = 0) → B q = Fref q) ∧
      (S.BoundaryIsFlat → ASDReference.EndReferenceCondition E S.boundary S.reference →
        ∀ R : ℝ, 1 ≤ R →
          (∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), R < p.2.val →
            ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
              a (ASDGeometry.endPoint G side p hp) = 0) →
          ∀ (J : ∀ q : ASDGeometry.Complement G, E.Fiber q →L[ℂ] E.Fiber q)
            (b : ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
            (∀ q v,
              b q v = -(LinearMap.trace ℂ (E.Fiber q)
                ((J q).comp (ASDAdjoint.AdjointFiber.toEnd _ (B q v))).toLinearMap).re / 2) →
            ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), R < p.2.val →
              ∀ hp : ASDGeometry.openEndMap (d := disk) side p ∉ range (Completion.surfaceMap disk),
                let q := ASDGeometry.endPoint G side p hp
                B q = 0 ∧ b q = 0)


open private smooth_test_through
  from KnotHolonomy.ProofExecution20261113.OriginalASDReferenceAndAffineConnectionHaveTheirActualCartanAction
open private originalFiberSmooth smoothOriginalSection_surjective_at
  from KnotHolonomy.ProofExecution20261113.NativeAdjointConnectionConstruction
open private original_reference_vanishes_at_flat_ends
  from KnotHolonomy.ProofExecution20261113.OriginalASDFlatReferenceGivesItsActualAffineCurvature

section Germ

set_option linter.style.haveILetI false

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

/-- For a smooth native connection, differentiating a smooth original section along a smooth
field gives a smooth section of the same fiber bundle. -/
private theorem smoothDirectionalSection (C : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (s : ASDAdjoint.OriginalSection E) (W : ASDConfiguration.VectorField (G := G)),
      ASDAdjoint.SmoothOriginalSection E s → ASDConfiguration.SmoothVectorField W →
      ASDAdjoint.SmoothOriginalSection E (fun x => C.val.val s x (W x)) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro s W hs hW
  change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
    (fun x => (⟨x, s x⟩ : TotalSpace SU2Model E.Fiber)) at hs
  have h := C.val.property.contMDiff.contMDiff (σ := s) (by simpa using hs.contMDiffOn)
  exact (contMDiffOn_univ.mp h).clm_bundle_apply hW

/-- The actual Cartan operators agree where the affine correction has zero germ. -/
private theorem nativeCartanAgreesOnZeroGerm
    (Aref A : ASDConfiguration.SmoothSU2Connection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (a : ASDAdjoint.CovariantTensor E 1),
      A.val.val = ASDAdjoint.addToConnection E Aref.val.val a →
      ∀ (q : ASDGeometry.Complement G), (∀ᶠ p in 𝓝 q, a p = 0) →
        ∀ (X Y : ASDConfiguration.VectorField (G := G)) (s : ASDAdjoint.OriginalSection E),
          ASDConfiguration.SmoothVectorField X → ASDConfiguration.SmoothVectorField Y →
          ASDAdjoint.SmoothOriginalSection E s →
          ASDClosedGraph.nativeCurvatureAction E A.val.val X Y s q =
            ASDClosedGraph.nativeCurvatureAction E Aref.val.val X Y s q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := originalFiberSmooth E
  intro a hA q hGerm X Y s hX hY hs
  have hSame (t : ASDAdjoint.OriginalSection E) (p : ASDGeometry.Complement G) (hp : a p = 0) :
      A.val.val t p = Aref.val.val t p := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hA, ASDAdjoint.addToConnection_apply, hp]
    simp [ASDAdjoint.AdjointFiber.toEnd]
  have hSecond (Z : ASDConfiguration.VectorField (G := G)) (hZ : ASDConfiguration.SmoothVectorField Z) :
      A.val.val (fun p => A.val.val s p (Z p)) q =
        Aref.val.val (fun p => Aref.val.val s p (Z p)) q := by
    let σ := fun p => A.val.val s p (Z p)
    let τ := fun p => Aref.val.val s p (Z p)
    have hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p, σ p⟩ : TotalSpace SU2Model E.Fiber)) :=
      smoothDirectionalSection E A s Z hs hZ
    have hτ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,SU2Model)) ∞
        (fun p => (⟨p, τ p⟩ : TotalSpace SU2Model E.Fiber)) :=
      smoothDirectionalSection E Aref s Z hs hZ
    have hστ : ∀ᶠ p in 𝓝 q, σ p = τ p := by
      filter_upwards [hGerm] with p hp
      exact congrArg (fun L : TangentSpace (𝓡 4) p →L[ℝ] E.Fiber p => L (Z p)) (hSame s p hp)
    calc
      A.val.val σ q = Aref.val.val σ q := hSame σ q hGerm.self_of_nhds
      _ = Aref.val.val τ q :=
        Aref.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
          (hσ.contMDiffAt.mdifferentiableAt (by simp))
          (hτ.contMDiffAt.mdifferentiableAt (by simp)) univ_mem hστ
  unfold ASDClosedGraph.nativeCurvatureAction
  rw [hSecond Y hY, hSecond X hX, hSame s q hGerm.self_of_nhds]

private theorem curvatureAgreesOnZeroGerm (Aref A : ASDConfiguration.SmoothSU2Connection E)
    (a : ASDAdjoint.CovariantTensor E 1) (Fref B : ASDClosedGraph.TwoForm E)
    (hA : A.val.val = ASDAdjoint.addToConnection E Aref.val.val a)
    (hFref : ASDClosedGraph.CurvatureRepresents E Aref.val.val Fref)
    (hB : ASDClosedGraph.CurvatureRepresents E A.val.val B)
    (q : ASDGeometry.Complement G) (hq : ∀ᶠ p in 𝓝 q, a p = 0) : B q = Fref q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  apply ContinuousAlternatingMap.ext
  intro v
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro t
  obtain ⟨X, hX, hXq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 0)
  obtain ⟨Y, hY, hYq⟩ := smooth_test_through (F := Model 4)
    (E := TangentSpace (𝓡 4)) q (v 1)
  obtain ⟨s, hs, hsq⟩ := smoothOriginalSection_surjective_at E q t
  have hAction := nativeCartanAgreesOnZeroGerm E Aref A a hA q hq X Y s hX hY hs
  have h := (hB X Y s hX hY hs q).symm.trans
    (hAction.trans (hFref X Y s hX hY hs q))
  have hv : ![v 0, v 1] = v := by
    funext i
    fin_cases i <;> rfl
  simpa only [hXq, hYq, hsq, hv, ASDAdjoint.AdjointFiber.toEnd,
    ASDAdjoint.FrobeniusEnd.toEnd] using h

end Germ

section End

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

/-- The strict outward-time tail stays a neighborhood in the same surface complement. -/
private theorem zeroGermOnOriginalEndTail
    (a : ASDAdjoint.CovariantTensor E 1) (R : ℝ)
    (ha : ∀ (side : Bool) (p : UnitS3 × Completion.PositiveTime), R < p.2.val →
      ∀ hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d),
        a (ASDGeometry.endPoint G side p hp) = 0)
    (side : Bool) (p : UnitS3 × Completion.PositiveTime) (ht : R < p.2.val)
    (hp : ASDGeometry.openEndMap (d := d) side p ∉ range (Completion.surfaceMap d)) :
    ∀ᶠ y in 𝓝 (ASDGeometry.endPoint G side p hp), a y = 0 := by
  let f := ASDGeometry.openEndMap (d := d) side
  let T : Set (UnitS3 × Completion.PositiveTime) := {y | R < y.2.val}
  have hT : IsOpen T := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
  have hf : Topology.IsOpenEmbedding f := by
    cases side
    · exact G.innerOpenEnd_openEmbedding
    · exact G.outerOpenEnd_openEmbedding
  let V : Set (ASDGeometry.Complement G) := {y | y.val ∈ f '' T}
  have hV : IsOpen V := (hf.isOpenMap T hT).preimage continuous_subtype_val
  have hq : ASDGeometry.endPoint G side p hp ∈ V := ⟨p, ht, rfl⟩
  filter_upwards [hV.mem_nhds hq] with y hy
  obtain ⟨p', hp', heq⟩ := hy
  have hp's : f p' ∉ range (Completion.surfaceMap d) := heq ▸ y.property
  have hy' : ASDGeometry.endPoint G side p' hp's = y := Subtype.ext heq
  exact hy' ▸ ha side p' hp' hp's

end End

set_option linter.style.haveILetI false in
theorem the_original_adjoint_correction_keeps_its_actual_flat_tail_curvature :
    ExpectedOriginalAdjointCorrectionKeepsItsActualFlatTailCurvature.{u} := by
  intro K disk nu omega S
  dsimp only
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro a A Fref B hA hFref hB
  have hLocal := curvatureAgreesOnZeroGerm S.bundle S.reference A a Fref B hA hFref hB
  refine ⟨hLocal, ?_⟩
  intro hFlat hEnds R hR ha J b hb side p hpR hp
  let q := ASDGeometry.endPoint S.completion side p hp
  have hFG := original_reference_vanishes_at_flat_ends S.bundle S.boundary S.reference
    hFlat hEnds Fref hFref side p (lt_of_le_of_lt hR hpR) hp
  have hAQ := zeroGermOnOriginalEndTail S.bundle a R ha side p hpR hp
  have hBQ : B q = 0 := (hLocal q hAQ).trans hFG
  refine ⟨hBQ, ?_⟩
  apply ContinuousAlternatingMap.ext
  intro v
  rw [hb q v, hBQ]
  have hEndZero :
      ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber q) (0 : ASDAdjoint.Fiber S.bundle q) = 0 := rfl
  simp [hEndZero]

end KnotHolonomy.ProofExecution20261113.OriginalAdjointCorrectionKeepsItsActualFlatTailCurvature
