import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyPullbackFrameSmooth
import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyPullbackFramePDE
import KnotHolonomy.Dots.Development.FlatCorrespondence.CollarComplementCover
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementBasedOriginalFamily

/-! Actual parameter smoothness of the constructed original family's
canonical full transport on every fixed endpoint-relative path class. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] complement_locallyPathConnected

variable (K : Representative) (b : Complement K)
  (p : (x : Complement K) → Path.Homotopic.Quotient b x)
  (S : TopologicalSpace.Opens ℝ) (hS : Convex ℝ (S : Set ℝ)) (h0 : (0 : ℝ) ∈ S)
  (ρ : S → (FundamentalGroup (Complement K) b →* SU2))
  (hsmooth : ∀ γ, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞ (fun t => (ρ t γ : Matrix2)))
  (A0 : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA0 : ∀ x v, A0 x v ∈ su2)
  (hreg0 : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
    (fun z : TangentBundle (𝓡 3) (Complement K) => A0 z.proj z.2))
  (hflat0 : ∀ x, complementCurvature K A0 x = 0)
  (hhol0 : complementFlatHolonomy K A0 hA0 hreg0 hflat0 b = ρ ⟨0, h0⟩)

/-- Genuine differentiability of each already constructed actual local
family frame, used only as the proved native transport input. -/
theorem complementBasedFamilyFrame_mdifferentiableAt (t : S) (i : Complement K)
    {x : Complement K} (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix2)
      (fun y => (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (y, t) : Matrix2)) x :=
  ((complementBasedFamilyFrame_contMDiffAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i
    (z := (x, t)) hx).comp x (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)

variable (η : Path.Homotopic.Quotient b (collarComplementCover K 0))

/-- Actual full parallel frame on unrestricted log-polar cover coordinates,
with the genuine access whisker and literal straight source paths. -/
def complementFamilyCollarFrame (z : CollarLogCoordinates × S) : SU2 :=
  familyPullbackFrame (complementSimplyConnectedOpenCover K)
    (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (fun t i x hx => complementBasedFamilyFrame_mdifferentiableAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t i hx)
    (fun t i x hx v => complementBasedFamilyForm_frame_PDE K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i t hx v)
    ⟨collarComplementCover K, (collarComplementCover_contMDiff K).continuous⟩ η
    (fun w => Path.Homotopic.Quotient.mk (Path.segment 0 w)) z

/-- The actual cover frame is jointly smooth in log-polar position and the
true signed family parameter. All geometric and frame inputs are discharged. -/
theorem complementFamilyCollarFrame_contMDiff :
    ContMDiff ((𝓘(ℝ, CollarLogCoordinates)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z => (complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η z : Matrix2)) :=
  familyPullbackFrame_contMDiff 𝓘(ℝ, ℝ) (complementSimplyConnectedOpenCover K) p ρ
    (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (fun t i x hx => complementBasedFamilyFrame_mdifferentiableAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t i hx)
    (fun t i x hx v => complementBasedFamilyForm_frame_PDE K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i t hx v)
    (fun t i j x => complementBasedFamilyFrame_transition K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (fun i z hz => complementBasedFamilyFrame_contMDiffAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i hz)
    hsmooth 𝓘(ℝ, CollarLogCoordinates)
    ⟨collarComplementCover K, (collarComplementCover_contMDiff K).continuous⟩
    (collarComplementCover_contMDiff K) η (fun w => Path.Homotopic.Quotient.mk (Path.segment 0 w))

/-- The same constructed full frame satisfies the actual native PDE for the
literal tangent pullback of the actual original family connection. -/
theorem complementFamilyCollarFrame_mvfderiv (t : S) (w : CollarLogCoordinates)
    (v : TangentSpace 𝓘(ℝ, CollarLogCoordinates) w) :
    mvfderiv 𝓘(ℝ, CollarLogCoordinates)
      (fun z => (complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η (z, t) : Matrix2)) w v =
      -(manifoldPullback 𝓘(ℝ, CollarLogCoordinates) (𝓡 3)
        (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t)
        (collarComplementCover K) w v *
        (complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η (w, t) : Matrix2)) :=
  familyPullbackFrame_mvfderiv (complementSimplyConnectedOpenCover K)
    (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)
    (fun t i x hx => complementBasedFamilyFrame_mdifferentiableAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t i hx)
    (fun t i x hx v => complementBasedFamilyForm_frame_PDE K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i t hx v)
    𝓘(ℝ, CollarLogCoordinates)
    ⟨collarComplementCover K, (collarComplementCover_contMDiff K).continuous⟩ η
    (fun z => Path.Homotopic.Quotient.mk (Path.segment 0 z)) t
    ((collarComplementCover_contMDiff K w).mdifferentiableAt (by simp)) v

end KnotHolonomy.Dots.Development.FlatCorrespondence
