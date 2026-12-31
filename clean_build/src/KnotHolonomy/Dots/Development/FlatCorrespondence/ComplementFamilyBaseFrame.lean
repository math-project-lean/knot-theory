import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementOriginalFamilyRegularity

/-! Smooth full-SU2 base normalization of the actually constructed original
family frames. Its varying based conjugation is computed and removed explicitly. -/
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

local instance familyBaseFrame_locallyPathConnected : LocallyPathConnectedSpace (Complement K) :=
  complement_locallyPathConnected K

/-- Actual image of the specified original representation base frame under
the constructed original frame family, retaining the full SU2 factor. -/
def complementFamilyBaseImage (t : S) : SU2 :=
  complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0
    ((complementSimplyConnectedOpenCover K).indexAt b) (b, t) *
    (show SU2 from representationBaseFrame (complementSimplyConnectedOpenCover K) p (ρ t))

/-- This actual varying based conjugation is genuinely smooth in parameter. -/
theorem complementFamilyBaseImage_contMDiff :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞
      (fun t => (complementFamilyBaseImage K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 t : Matrix2)) := by
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) ∞
      (fun t : S => (complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0
        ((complementSimplyConnectedOpenCover K).indexAt b) (b, t) : Matrix2)) := by
    intro t
    exact (complementOriginalFamilyFrame_contMDiffAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 _
      (z := (b, t)) ((complementSimplyConnectedOpenCover K).mem_baseSet_at b)).comp t
      (contMDiffAt_const.prodMk contMDiffAt_id)
  have hs := su2Inverse_contMDiff 𝓘(ℝ, ℝ)
    (fun t : S => ρ t (bundlePathFrame (complementSimplyConnectedOpenCover K) p b))
    (hsmooth (bundlePathFrame (complementSimplyConnectedOpenCover K) p b))
  exact matrix_contMDiff_mul 𝓘(ℝ, ℝ) hf hs

include hhol0 in
/-- The genuine initial reconstruction proves identity based correction at
time zero, rather than merely a conjugacy class agreement. -/
theorem complementFamilyBaseImage_initial :
    complementFamilyBaseImage K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 ⟨0, h0⟩ = 1 := by
  simp only [complementFamilyBaseImage, complementOriginalFamilyFrame, temporalOriginalFrame_initial]
  rw [← hhol0]
  exact initialComplementFrame_baseFrame K A0 hA0 hreg0 hflat0 b p

/-- Corrected original local frames, by the actual smooth inverse base image. -/
def complementBasedFamilyFrame (i : Complement K) (z : Complement K × S) : SU2 :=
  (complementFamilyBaseImage K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 z.2)⁻¹ *
    complementOriginalFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i z

theorem complementBasedFamilyFrame_contMDiffAt (i : Complement K) {z : Complement K × S}
    (hz : z.1 ∈ (complementSimplyConnectedOpenCover K).baseSet i) :
    ContMDiffAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Matrix2) ∞
      (fun w => (complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i w : Matrix2)) z := by
  have hb := ((su2Inverse_contMDiff 𝓘(ℝ, ℝ) _
    (complementFamilyBaseImage_contMDiff K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0)).comp
      (contMDiff_snd (I := 𝓡 3))).contMDiffAt (x := z)
  exact (matrix_contDiff_mul_coordinates contDiff_fst contDiff_snd).contDiffAt.comp_contMDiffAt
    (hb.prodMk_space (complementOriginalFamilyFrame_contMDiffAt K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i hz))

include hhol0 in
/-- The same actual representation transitions remain valid after correction. -/
theorem complementBasedFamilyFrame_transition (i j x : Complement K) (t : S) :
    complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 j (x, t) *
      representationTransition (complementSimplyConnectedOpenCover K) p (ρ t) i j x =
      complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, t) := by
  simp only [complementBasedFamilyFrame, mul_assoc,
    complementOriginalFamilyFrame_transition K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 hhol0 i j x t]

/-- Exact full-SU2 base normalization at every genuine parameter value. -/
theorem complementBasedFamilyFrame_base (t : S) :
    complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0
      ((complementSimplyConnectedOpenCover K).indexAt b) (b, t) *
      (show SU2 from representationBaseFrame (complementSimplyConnectedOpenCover K) p (ρ t)) = 1 := by
  simp only [complementBasedFamilyFrame, mul_assoc]
  exact inv_mul_cancel _

include hhol0 in
/-- The corrected frame family retains exactly the original initial frames. -/
theorem complementBasedFamilyFrame_initial (i x : Complement K) :
    complementBasedFamilyFrame K b p S hS h0 ρ hsmooth A0 hA0 hreg0 hflat0 i (x, ⟨0, h0⟩) =
      initialComplementFrame K A0 hA0 hreg0 hflat0 b p i x := by
  rw [complementBasedFamilyFrame, complementFamilyBaseImage_initial K b p S hS h0 ρ hsmooth
    A0 hA0 hreg0 hflat0 hhol0, inv_one, one_mul]
  exact temporalOriginalFrame_initial (𝓡 3) S hS h0 (complementSimplyConnectedOpenCover K) p ρ hsmooth
    (complementTemporalPartition K) _ i x

end KnotHolonomy.Dots.Development.FlatCorrespondence
