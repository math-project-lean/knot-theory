import KnotHolonomy.Dots.Development.FlatCorrespondence.InitialComplementFrames
import KnotHolonomy.Dots.Development.FlatCorrespondence.TemporalOriginalFrames
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementFrameFlatness
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementTemporalForm

/-! Actual original flat connection forms of a genuine representation family,
starting from a realized initial original connection. The form is constructed
by spatial descent of the actual temporally transported frames. -/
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

local instance originalFamilyComplement_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- Actual original full-SU2 chart frames of the family. -/
def complementOriginalFamilyFrame (i : Complement K) (z : Complement K × S) : SU2 :=
  temporalOriginalFrame (𝓡 3) S hS h0 (complementSimplyConnectedOpenCover K) p ρ hsmooth
    (complementTemporalPartition K) (initialComplementFrame K A0 hA0 hreg0 hflat0 b p) i z

/-- True joint frame smoothness is derived from the reconstructed initial
connection and the constructed temporal ODE, on the actual canonical patches. -/
theorem complementOriginalFamilyFrame_contMDiffAt (i : Complement K) {z : Complement K × S}
    (hz : z.1 ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun w => (complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i w : Matrix2)) z :=
  temporalOriginalFrame_contMDiffAt (𝓡 3) S hS h0 (complementSimplyConnectedOpenCover K) p ρ hsmooth
    (complementTemporalPartition K) _ (complementTemporalPartition_subordinate K)
    (fun i x hx => (initialComplementFrame_contMDiffAt K A0 hA0 hreg0 hflat0 b p i hx).contMDiffWithinAt) i hz

theorem complementOriginalFamilyFrame_slice_contMDiffOn (i : Complement K) (t : S) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, Matrix2) ∞
      (fun x => (complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, t) : Matrix2))
      ((complementSimplyConnectedOpenCover K).baseSet i) :=
  temporalOriginalFrame_slice_contMDiffOn (𝓡 3) S hS h0 (complementSimplyConnectedOpenCover K) p ρ hsmooth
    (complementTemporalPartition K) _ (complementTemporalPartition_subordinate K)
    (fun i x hx => (initialComplementFrame_contMDiffAt K A0 hA0 hreg0 hflat0 b p i hx).contMDiffWithinAt) i t

/-- The actual global original one-form at every true signed parameter. -/
def complementOriginalFamilyForm (t : S) : TangentMatrixForm (𝓡 3) (M := Complement K) :=
  nativeFrameConnection (𝓡 3) (complementSimplyConnectedOpenCover K)
    (fun i x => complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, t))

/-- Every literal coefficient lies in the original su2 algebra. -/
theorem complementOriginalFamilyForm_su2 (t : S) (x : Complement K) (v : TangentSpace (𝓡 3) x) :
    complementOriginalFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t x v ∈ su2 :=
  nativeFrameConnection_mem_su2 (𝓡 3) (complementSimplyConnectedOpenCover K) _
    (fun i y hy => ((complementOriginalFamilyFrame_slice_contMDiffOn K b p S hS h0 ρ hsmooth
      A0 hA0 hreg0 hflat0 i t y hy).contMDiffAt
        ((complementSimplyConnectedOpenCover K).isOpen_baseSet i |>.mem_nhds hy)).mdifferentiableAt (by simp)) x v

variable (hhol0 : complementFlatHolonomy K A0 hA0 hreg0 hflat0 b = ρ ⟨0, h0⟩)
include hhol0

/-- Initial full holonomy identification discharges genuine family frame
compatibility, retaining the actual representation transitions. -/
theorem complementOriginalFamilyFrame_transition (i j x : Complement K) (t : S) :
    complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 j (x, t) *
      representationTransition (complementSimplyConnectedOpenCover K) p (ρ t) i j x =
      complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, t) := by
  apply temporalOriginalFrame_transition
  intro i j y
  rw [← hhol0]
  exact initialComplementFrame_transition K A0 hA0 hreg0 hflat0 b p i j y

/-- Each actual parameter slice has genuine global native tangent smoothness. -/
theorem complementOriginalFamilyForm_contMDiff (t : S) :
    ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) =>
        complementOriginalFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t z.proj z.2) :=
  nativeFrameConnection_contMDiff (𝓡 3) (complementSimplyConnectedOpenCover K) p (ρ t) _
    (fun i j x => complementOriginalFamilyFrame_transition K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (fun i => complementOriginalFamilyFrame_slice_contMDiffOn K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i t)

/-- The existing literal complement curvature vanishes for each constructed
original slice, with no flatness input for the later family members. -/
theorem complementOriginalFamilyForm_flat (t : S) (x : Complement K) :
    complementCurvature K (complementOriginalFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t) x = 0 :=
  nativeFrameConnection_complement_flat K (complementSimplyConnectedOpenCover K) p (ρ t) _
    (fun i j x => complementOriginalFamilyFrame_transition K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i j x t)
    (fun i => complementOriginalFamilyFrame_slice_contMDiffOn K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i t) x

omit hhol0 in
/-- The literal initial original form is recovered exactly. -/
theorem complementOriginalFamilyForm_initial :
    complementOriginalFamilyForm K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 ⟨0, h0⟩ = A0 := by
  have he : (fun i x => complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, ⟨0, h0⟩)) =
      initialComplementFrame K A0 hA0 hreg0 hflat0 b p := by
    funext i x
    exact temporalOriginalFrame_initial (𝓡 3) S hS h0 (complementSimplyConnectedOpenCover K) p ρ hsmooth
      (complementTemporalPartition K) _ i x
  unfold complementOriginalFamilyForm
  rw [he]
  exact initialComplementFrame_connection K A0 hA0 hreg0 hflat0 b p

end KnotHolonomy.Dots.Development.FlatCorrespondence
