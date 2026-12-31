import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFamilyBaseFrame
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFrameHolonomy

/-! Actual based original flat family realizing the exact full representation.
Smooth base correction removes the computed conjugation, with native carriers unchanged. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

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

local instance basedFamilyComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

theorem complementBasedFamilyFrame_slice_contMDiffOn (i : Complement K) (t : S) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun x => (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, t) : Matrix2))
      ((complementSimplyConnectedOpenCover K).baseSet i) := by
  intro x hx
  exact ((complementBasedFamilyFrame_contMDiffAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i
    (z := (x, t)) hx).comp x (contMDiffAt_id.prodMk contMDiffAt_const)).contMDiffWithinAt

/-- Actual original form after the genuine smooth full base-frame correction. -/
def complementBasedFamilyForm (t : S) : TangentMatrixForm (𝓡 3) (M := Complement K) :=
  nativeFrameConnection (𝓡 3) (complementSimplyConnectedOpenCover K)
    (fun i x => complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, t))

theorem complementBasedFamilyForm_su2 (t : S) (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t x v ∈ su2 :=
  nativeFrameConnection_mem_su2 (𝓡 3) (complementSimplyConnectedOpenCover K) _
    (fun i y hy => ((complementBasedFamilyFrame_slice_contMDiffOn K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 i t y hy).contMDiffAt
        ((complementSimplyConnectedOpenCover K).isOpen_baseSet i |>.mem_nhds hy)).mdifferentiableAt (by simp)) x v

include hhol0

/-- The actual corrected original family remains jointly smooth on the true
spatial tangent product and signed parameter manifold. -/
theorem complementBasedFamilyForm_joint_contMDiff :
    ContMDiff ((𝓡 3).tangent.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) × S =>
        complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 z.2 z.1.proj z.1.2) :=
  nativeFrameConnection_family_contMDiff (𝓡 3) 𝓘(ℝ, ℝ) (complementSimplyConnectedOpenCover K) p ρ _
    (fun t i j x => complementBasedFamilyFrame_transition K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (fun i z hz => (complementBasedFamilyFrame_contMDiffAt K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 i hz.1).contMDiffWithinAt)

theorem complementBasedFamilyForm_contMDiff (t : S) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t z.proj z.2) :=
  nativeFrameConnection_contMDiff (𝓡 3) (complementSimplyConnectedOpenCover K) p (ρ t) _
    (fun i j x => complementBasedFamilyFrame_transition K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (fun i => complementBasedFamilyFrame_slice_contMDiffOn K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i t)

theorem complementBasedFamilyForm_flat (t : S) (x : Complement K) :
    complementCurvature K (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t) x = 0 :=
  nativeFrameConnection_complement_flat K (complementSimplyConnectedOpenCover K) p (ρ t) _
    (fun i j x => complementBasedFamilyFrame_transition K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (fun i => complementBasedFamilyFrame_slice_contMDiffOn K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i t) x

/-- The corrected full local columns satisfy the original native frame PDE. -/
theorem complementBasedFamilyForm_frame_PDE (i : Complement K) (t : S) {x : Complement K}
    (hx : x ∈ (complementSimplyConnectedOpenCover K).baseSet i) (v : TangentSpace (𝓡 3) x) :
    mvfderiv (𝓡 3) (fun y => (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 i (y, t) : Matrix2)) x v =
      -(complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t x v *
        (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, t) : Matrix2)) :=
  nativeFrameConnection_frame_PDE (𝓡 3) (complementSimplyConnectedOpenCover K) p (ρ t) _
    (fun i j x => complementBasedFamilyFrame_transition K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (fun j y hy => ((complementBasedFamilyFrame_slice_contMDiffOn K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 j t y hy).contMDiffAt
        ((complementSimplyConnectedOpenCover K).isOpen_baseSet j |>.mem_nhds hy)).mdifferentiableAt (by simp)) i hx v

/-- Literal canonical full-SU2 holonomy of the actual corrected original form
is the supplied representation at every parameter, with no conjugation left. -/
theorem complementBasedFamilyForm_holonomy (t : S) :
    complementFlatHolonomy K (complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t)
      (complementBasedFamilyForm_su2 K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t)
      (complementBasedFamilyForm_contMDiff K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 t)
      (complementBasedFamilyForm_flat K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 t) b = ρ t :=
  complementFlatHolonomy_of_normalizedFrame K _ _ _ _ (complementSimplyConnectedOpenCover K)
    (fun i x => complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, t))
    (fun j y hy => ((complementBasedFamilyFrame_slice_contMDiffOn K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 j t y hy).contMDiffAt
        ((complementSimplyConnectedOpenCover K).isOpen_baseSet j |>.mem_nhds hy)).mdifferentiableAt (by simp))
    (fun i x hx v => complementBasedFamilyForm_frame_PDE K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 hhol0 i t hx v) b p (ρ t)
    (fun i j x => complementBasedFamilyFrame_transition K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (complementBasedFamilyFrame_base K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t)

/-- The actual based correction preserves the literal initial original form. -/
theorem complementBasedFamilyForm_initial :
    complementBasedFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 ⟨0, h0⟩ = A0 := by
  have he : (fun i x => complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, ⟨0, h0⟩)) =
      initialComplementFrame K A0 hA0 hreg0 hflat0 b p := by
    funext i x
    exact complementBasedFamilyFrame_initial K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i x
  unfold complementBasedFamilyForm
  rw [he]
  exact initialComplementFrame_connection K A0 hA0 hreg0 hflat0 b p

end KnotHolonomy.Dots.Development.FlatCorrespondence
