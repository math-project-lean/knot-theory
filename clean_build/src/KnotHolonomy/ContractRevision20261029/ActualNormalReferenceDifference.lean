import KnotHolonomy.ContractRevision20261029.ActualParallelResidueDifferential

/-!
The ORIGINAL NormalReferenceEquation acts on every actual smooth complement
section, not just sections initially presented as restrictions of global
ambient sections. The proof uses the already established actual smooth
ambient germ extension and the native connection's germ locality. The
ambient reference remains the SAME physical Abar from Raw; no independent
canonical characteristic reference B0 is substituted.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261026
open NativeActualComplementSectionExtension NativeActualComplementConnectionRestriction
open NativeActualComplementSU2Connection

namespace KnotHolonomy.ContractRevision20261029.ActualNormalReferenceDifference
attribute [local instance] Classical.propDecidable
universe u
variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

/-- Exact same normal reference equation on all original globally smooth
complement sections and every original tangent vector, including outside the
reduction neighborhood. No global ambient extension hypothesis remains. -/
theorem normalReference_all_sections
    (R : NormalReduction E) (omega : ℝ)
    (eta : letI := G.ambientCharts;
      (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (Abar : AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E)
    (hN : NormalReferenceEquation E R omega eta Abar A)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : ASDGeometry.Complement G)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) q) :
    A.val.val s q v = actualComplementConnection G E Abar s q v -
      (if hq : q.val ∈ R.neighborhood then
        (omega * eta q v) • residueAction E R ⟨q.val, hq⟩ (s q) else 0) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  letI : ContMDiffVectorBundle ∞ SU2Model E.Fiber (𝓡 4) :=
    NativeOpenSectionExtension.openSmoothVectorBundle E.bundle G.complementOpen
  obtain ⟨t, ht, htg⟩ := actualComplementSection_exists_smoothAmbient_germ G E s hs q
  have hg : ∀ᶠ p in 𝓝 q, t p.val = s p := by
    filter_upwards [continuous_subtype_val.continuousAt htg] with p hp
    exact hp.trans (actualComplementZeroExtension_apply G E s p)
  have hsd := hs.mdifferentiable (by simp) q
  have htd : MDifferentiableAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model))
      (fun p : ASDGeometry.Complement G =>
        (TotalSpace.mk' SU2Model p (t p.val) : TotalSpace SU2Model E.Fiber)) q := by
    apply hsd.congr_of_eventuallyEq
    filter_upwards [hg] with p hp
    exact congrArg (fun z : E.Fiber p =>
      (TotalSpace.mk' SU2Model p z : TotalSpace SU2Model E.Fiber)) hp
  have hA := A.val.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    htd hsd Filter.univ_mem hg
  have hn := hN t ht q v
  have hr := restriction_apply_of_germ G E Abar s hs q t ht htg v
  erw [congrArg (fun L => L v) hA, ← hr, hg.self_of_nhds] at hn
  exact hn

/-- The actual connection difference on the full original normal neighborhood,
with the original minus sign, omega, eta and i(2P-Id) retained literally. -/
theorem normalReference_difference_on_neighborhood
    (R : NormalReduction E) (omega : ℝ)
    (eta : letI := G.ambientCharts;
      (q : ASDGeometry.Complement G) → TangentSpace (𝓡 4) q →L[ℝ] ℝ)
    (Abar : AmbientConnection E) (A : ASDConfiguration.SmoothSU2Connection E)
    (hN : NormalReferenceEquation E R omega eta Abar A)
    (s : ASDConfiguration.Section E) (hs : ASDConfiguration.SmoothSection E s)
    (q : ASDGeometry.Complement G) (hq : q.val ∈ R.neighborhood)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) q) :
    A.val.val s q v - actualComplementConnection G E Abar s q v =
      -(omega * eta q v) • residueAction E R ⟨q.val, hq⟩ (s q) := by
  have h := normalReference_all_sections G E R omega eta Abar A hN s hs q v
  simp only [dif_pos hq] at h
  rw [h]
  simp only [neg_smul, neg_one_smul]
  module

/-- Direct same-Raw caller: GeometryConditions supplies exactly the original
normalReference field; no replacement reference or extra compatibility input. -/
theorem raw_normalReference_difference {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)
    (s : ASDConfiguration.Section S.bundle) (hs : ASDConfiguration.SmoothSection S.bundle s)
    (q : ASDGeometry.Complement S.completion) (hq : q.val ∈ S.normalReduction.neighborhood)
    (v : letI := S.completion.ambientCharts; TangentSpace (𝓡 4) q) :
    S.reference.val.val s q v -
      actualComplementConnection S.completion S.bundle S.ambientReference s q v =
      -(omega * S.angularForm q v) • residueAction S.bundle S.normalReduction
        ⟨q.val, hq⟩ (s q) :=
  normalReference_difference_on_neighborhood S.completion S.bundle S.normalReduction
    omega S.angularForm S.ambientReference S.reference hS.normalReference s hs q hq v

#print axioms normalReference_all_sections
#print axioms raw_normalReference_difference
end KnotHolonomy.ContractRevision20261029.ActualNormalReferenceDifference
end
