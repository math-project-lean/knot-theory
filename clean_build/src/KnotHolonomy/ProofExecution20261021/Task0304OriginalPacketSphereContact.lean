import KnotHolonomy.ProofExecution20261021.Task0304BallSafeDependentPacket

/-! The entire unit-sphere contact set of the literal original chosen packet.
All data belong to the supplied packet P.  No extra boundary or neatness
condition is imposed on the original slice witness or its chosen embedding. -/

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
set_option maxRecDepth 4096
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalPacketSphereContact
open Set Function _root_.Topology
open KnotHolonomy.Geometry SurfaceLocalGeometry SurfaceGenus SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open Task0304BallSafeDependentPacket

private theorem packet_contact_data
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    0 < P.aS ∧
    (∀ (z : Circle) (r : ℝ), r < 1 → ‖P.H (z,r)‖ < 1) ∧
    (∀ z : Circle,
      P.F (z,⟨1,by norm_num,le_rfl⟩) =
        P.iF (curve P.fF P.bcF (P.qF z,P.aF))) ∧
    (∀ z : Circle,
      P.fF (curve P.fF P.bcF (P.qF z,P.aF)) = 1-P.aF) := by
  have h := P.facts
  unfold ballSafePacketFacts at h
  rcases h with ⟨hBoundary,hBasis,hBasisSmooth,
    hJSmooth,hJF,hJS,hJzero,hJder,
    hUopen,hUaxis,hJinj,hDelta,hDeltaF,hDeltaS,
    hTcompact,hTU,hTembed,hAopen,hAaxis,hAT,hAembed,
    hVopen,hVaxis,hVA,hVder,
    hVgopen,hVgaxis,hVgV,hCaptureF,hCaptureS,hVgder,
    hKappa,hKappaF,hKappaS,hTau,hTauDelta,hTauF,hTauS,hTauKappa,
    hcSmooth,hcInj,hcBounds,hcSum,hcFirst,hcSecond,hcDer,hcFirstIff,hcSecondIff,
    hcFirstDer,hcSecondDer,hcFval,hcSval,hGraph,
    hHball,hHstrict,hHbefore,hRest⟩
  have haS : 0 < P.aS := by
    change 0 < (P.cS (-1)).val
    rw [hcSval]
    have hsum := hcSum (-1)
    rw [hcFirst (-1) le_rfl,zero_add] at hsum
    exact hsum
  refine ⟨haS,hHbefore,?_,?_⟩
  · intro z
    have hsval : (P.cS 1).val = 0 :=
      (hcSval 1).trans (hcSecond 1 le_rfl)
    have hs : P.cS 1 = P.zeroS := Subtype.ext hsval
    change P.J (z,(0,(P.cF 1,P.cS 1))) = P.CF z (P.cF 1).val
    rw [hs]
    exact hJF z (P.cF 1)
  · intro z
    exact collarHomeomorph_value P.fF P.bcF (P.qF z,P.cF 1)

private theorem retained_slice_norm_lt_one
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (haS : 0 < P.aS) (p : w.surface.core.carrier) (hp : p ∈ P.RS) :
    ‖P.iS p‖ < 1 := by
  have hnotBoundary : ¬ boundaryModel.IsBoundaryPoint p := by
    intro hb
    have hf : P.fS p = 1 := P.bcS.1 p hb
    change P.fS p ≤ 1-P.aS at hp
    rw [hf] at hp
    linarith
  have hInterior :=
    (boundaryModel.isInteriorPoint_iff_not_isBoundaryPoint p).mpr hnotBoundary
  exact P.v.interior_mem p hInterior

/-- For every supplied original packet, its entire unit-sphere contact set
is exactly its retained physical Seifert piece. -/
theorem original_packet_sphere_contact_iff
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w)
    (x : KnotHolonomy.Unknotting.SphereChart.E4) :
    (x ∈ P.K ∧ ‖x‖ = 1) ↔ x ∈ P.iF '' P.RF := by
  obtain ⟨haS,hBefore,hEndpoint,hLevel⟩ := packet_contact_data m hm h2 w P
  constructor
  · rintro ⟨hx,hNorm⟩
    change (x ∈ P.iF '' P.RF ∨ x ∈ Set.range P.F) ∨ x ∈ P.iS '' P.RS at hx
    rcases hx with (hxF | hxA) | hxS
    · exact hxF
    · rcases hxA with ⟨⟨z,r⟩,rfl⟩
      have hnotlt : ¬ r.val < 1 := by
        intro hlt
        have hStrict := hBefore z r.val hlt
        change ‖P.F (z,r)‖ < 1 at hStrict
        linarith
      have hrval : r.val = 1 :=
        le_antisymm r.property.2 (not_lt.mp hnotlt)
      have hr : r = (⟨1,by norm_num,le_rfl⟩ : ↥(Icc (-1 : ℝ) 1)) :=
        Subtype.ext hrval
      refine ⟨curve P.fF P.bcF (P.qF z,P.aF),?_,?_⟩
      · exact (hLevel z).le
      · rw [hr]
        exact (hEndpoint z).symm
    · rcases hxS with ⟨p,hp,hpx⟩
      have hStrict := retained_slice_norm_lt_one m hm h2 w P haS p hp
      rw [hpx] at hStrict
      exfalso
      linarith
  · intro hxF
    refine ⟨Or.inl (Or.inl hxF),?_⟩
    rcases hxF with ⟨p,hp,rfl⟩
    change ‖(P.FF.embedding p : KnotHolonomy.Unknotting.SphereChart.E4)‖ = 1
    exact _root_.mem_sphere_zero_iff_norm.mp (P.FF.embedding p).property

/-- Set form of the exact full contact equality, on the same packet P. -/
theorem original_packet_sphere_contact_eq
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (P : BallSafeChosenPacket m hm h2 w) :
    P.K ∩ Metric.sphere (0 : KnotHolonomy.Unknotting.SphereChart.E4) 1 =
      P.iF '' P.RF := by
  ext x
  simpa only [Set.mem_inter_iff,_root_.mem_sphere_zero_iff_norm] using
    original_packet_sphere_contact_iff m hm h2 w P x

end KnotHolonomy.ProofExecution20261021.Task0304OriginalPacketSphereContact
