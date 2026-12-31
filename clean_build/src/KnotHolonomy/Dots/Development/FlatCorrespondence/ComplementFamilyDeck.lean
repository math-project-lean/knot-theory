import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFamilyCollarFrame
import KnotHolonomy.Dots.Development.FlatCorrespondence.PullbackFrameDeckHolonomy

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

variable (η : Path.Homotopic.Quotient b (collarComplementCover K 0))

/-- The literal based return class of an actual collar-cover translation,
using the unchanged access whisker and actual straight source path. -/
def collarBasedDeckClass (d : CollarLogCoordinates)
    (hd : collarComplementCover K d = collarComplementCover K 0) :
    FundamentalGroup (Complement K) b :=
  (η.trans (((Path.Homotopic.Quotient.mk (Path.segment 0 d)).map
    ⟨collarComplementCover K, (collarComplementCover_contMDiff K).continuous⟩).cast rfl hd.symm)).trans η.symm

/-- Exact full-SU2 deck law for the ACTUAL constructed collar frame. The
factor is the original rho on the literal based projected return class. -/
theorem complementFamilyCollarFrame_deck (d : CollarLogCoordinates)
    (hd : ∀ w, collarComplementCover K (w + d) = collarComplementCover K w)
    (w : CollarLogCoordinates) (t : S) :
    complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η (w + d, t) =
      complementFamilyCollarFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 η (w, t) *
        ρ t (collarBasedDeckClass K b η d (by simpa only [zero_add] using hd 0)) := by
  let C := complementSimplyConnectedOpenCover K
  let A := complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0
  let F := complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0
  let hD := fun t i x hx => complementBasedFamilyFrame_mdifferentiableAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t i (x := x) hx
  let hP := fun t i x hx v => complementBasedFamilyForm_frame_PDE K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i t (x := x) hx v
  have hh : parallelFrameHolonomy C (A t) (fun i x => F i (x, t)) (hD t) (hP t) b = ρ t := by
    calc
      _ = complementFlatHolonomy K (A t)
          (complementBasedFamilyForm_su2 K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t)
          (complementBasedFamilyForm_contMDiff K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 t)
          (complementBasedFamilyForm_flat K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 t) b :=
        (complementFlatHolonomy_eq_frameHolonomy K (A t)
          (complementBasedFamilyForm_su2 K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t)
          (complementBasedFamilyForm_contMDiff K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 t)
          (complementBasedFamilyForm_flat K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 t)
          C (fun i x => F i (x, t)) (hD t) (hP t) b).symm
      _ = ρ t := complementBasedFamilyForm_holonomy K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 t
  have ht : MDifferentiable 𝓘(ℝ, CollarLogCoordinates) 𝓘(ℝ, CollarLogCoordinates)
      (fun v => v + d) :=
    (show ContDiff ℝ 1 (fun v : CollarLogCoordinates => v + d) from
      contDiff_id.add contDiff_const).contMDiff.mdifferentiable one_ne_zero
  have he := familyPullbackFrame_deck_holonomy C A F hD hP
    (⟨collarComplementCover K, (collarComplementCover_contMDiff K).continuous⟩ : C(CollarLogCoordinates, Complement K)) η
    (fun v => Path.Homotopic.Quotient.mk (Path.segment 0 v)) (fun v => v + d)
    ((collarComplementCover_contMDiff K).mdifferentiable (by simp)) ht hd t w
  rw [hh] at he
  have hloop :
      ((η.trans (((Path.Homotopic.Quotient.mk (Path.segment 0 (0 + d))).map
        ⟨collarComplementCover K, (collarComplementCover_contMDiff K).continuous⟩).cast
          rfl (hd 0).symm)).trans η.symm) =
        collarBasedDeckClass K b η d (by simpa only [zero_add] using hd 0) := by
    change (η.trans (Path.Homotopic.Quotient.mk
      (((Path.segment 0 (0 + d)).map (collarComplementCover_contMDiff K).continuous).cast
        rfl (hd 0).symm))).trans η.symm =
      (η.trans (Path.Homotopic.Quotient.mk
        (((Path.segment 0 d).map (collarComplementCover_contMDiff K).continuous).cast
          rfl (show collarComplementCover K 0 = collarComplementCover K d from
            by simpa only [zero_add] using (hd 0).symm)))).trans η.symm
    apply congrArg (fun γ : Path (collarComplementCover K 0) (collarComplementCover K 0) =>
      (η.trans (Path.Homotopic.Quotient.mk γ)).trans η.symm)
    apply Path.ext
    funext u
    change collarComplementCover K (Path.segment 0 (0 + d) u) =
      collarComplementCover K (Path.segment 0 d u)
    rw [zero_add]
  rw [hloop] at he
  exact he

end KnotHolonomy.Dots.Development.FlatCorrespondence
