import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarImmersionNeighborhood
import KnotHolonomy.ProofExecution20261021.Task0304UniformClosedBoxInOpenSeam
import KnotHolonomy.ProofExecution20261021.Task0304OrientedAxisExactQuadrantRoundingProfile
import KnotHolonomy.ProofExecution20261021.Task0304CompactEmbeddingOpenCapture

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedOrientedAxisExactRoundingProfilePlacement

open Set Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSliceJointCollarImmersionNeighborhood
open Task0304UniformClosedBoxInOpenSeam
open Task0304OrientedAxisExactQuadrantRoundingProfile

open Task0304CompactEmbeddingOpenCapture

theorem original_slice_globally_captured_oriented_axis_exact_rounding_profile_placement
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) : by
  exact (
      let SF := physicalPositiveSurface m hm
      let FF := physicalPositiveSeifertSurface m hm
      let fF := initialRelativeFunction (S := SF.core.carrier)
      let bcF := core_boundary_conditions SF.core
      let fS := initialRelativeFunction (S := w.surface.core.carrier)
      let bcS := core_boundary_conditions w.surface.core
      ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
        (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
        (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
          (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)) ∧
        ∃ B : Circle → Module.Basis (Fin 4) ℝ E4,
          (∀ z : Circle,
            let pF := SF.boundary.map z
            let pS := w.surface.boundary.map (e z)
            let WF := normalizedInwardField fF bcF pF
            let WS := normalizedInwardField fS bcS pS
            let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
            let T := deriv (fun r : ℝ =>
              OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
            let AF := mvfderiv boundaryModel
              (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
            let AS := mvfderiv boundaryModel
              (fun p : w.surface.core.carrier => v.embedding p) pS WS
            (B z : Fin 4 → E4) = ![N, T, AF, AS]) ∧
          (∀ i : Fin 4,
            ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z i)) ∧
          let epsF := collarWidth fF bcF
          let epsS := collarWidth fS bcS
          letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
          letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
          let IF := ↥(Set.Icc (0 : ℝ) epsF)
          let IS := ↥(Set.Icc (0 : ℝ) epsS)
          let zeroF : IF := ⟨0, le_rfl, (collarWidth_spec fF bcF).1.le⟩
          let zeroS : IS := ⟨0, le_rfl, (collarWidth_spec fS bcS).1.le⟩
          let qF : Circle → ↥(boundaryModel.boundary SF.core.carrier) := fun z =>
            ⟨SF.boundary.map z, by
              rw [← SF.boundary.wholeBoundary]
              exact ⟨z, rfl⟩⟩
          let qS : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
            ⟨w.surface.boundary.map (e z), by
              rw [← w.surface.boundary.wholeBoundary]
              exact ⟨e z, rfl⟩⟩
          let CF : Circle → ℝ → E4 := fun z t =>
            (FF.embedding (curve fF bcF (qF z, t)) : E4)
          let CS : Circle → ℝ → E4 := fun z t =>
            v.embedding (curve fS bcS (qS z, t))
          let q : Circle → E4 := fun z =>
            OrientedSphereChart.ambientMap (finalBoundary m hm z)
          let N : Circle → E4 := fun z =>
            fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
          let AF : Circle → E4 := fun z =>
            let pF := SF.boundary.map z
            mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : E4))
              pF (normalizedInwardField fF bcF pF)
          let AS : Circle → E4 := fun z =>
            let pS := w.surface.boundary.map (e z)
            mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
              pS (normalizedInwardField fS bcS pS)
          let J : Circle × (ℝ × (IF × IS)) → E4 := fun a =>
            CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
          ContMDiff ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
            𝓘(ℝ, E4) ∞ J ∧
          (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
          (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
          (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
          (∀ z : Circle,
            HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
            HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0) ∧
          ∃ U : Set (Circle × (ℝ × (IF × IS))),
            IsOpen U ∧ (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ U) ∧ Set.InjOn J U ∧
            ∃ δ : ℝ, 0 < δ ∧ δ < epsF ∧ δ < epsS ∧
              let Tδ : Set (Circle × (ℝ × (IF × IS))) :=
                {a | |a.2.1| ≤ δ ∧ a.2.2.1.val ≤ δ ∧ a.2.2.2.val ≤ δ}
              IsCompact Tδ ∧ Tδ ⊆ U ∧
                Topology.IsEmbedding (fun a : Tδ => J a.val) ∧
                let Aδ : Set (Circle × (ℝ × (IF × IS))) :=
                  {a | |a.2.1| < δ ∧ a.2.2.1.val < δ ∧ a.2.2.2.val < δ}
                IsOpen Aδ ∧
                  (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Aδ) ∧
                  Aδ ⊆ Tδ ∧ Topology.IsEmbedding (fun a : Aδ => J a.val) ∧
                  ∃ V : Set (Circle × (ℝ × (IF × IS))),
                    IsOpen V ∧
                      (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ V) ∧
                      V ⊆ Aδ ∧
                      (∀ p ∈ V, Function.Bijective
                        (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                          𝓘(ℝ, E4) J p)) ∧
                      let WF : Set SF.core.carrier := {x | 1 - δ < fF x}
                      let WS : Set w.surface.core.carrier := {x | 1 - δ < fS x}
                      ∃ Vg : Set (Circle × (ℝ × (IF × IS))),
                        IsOpen Vg ∧
                          (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Vg) ∧
                          Vg ⊆ V ∧
                          (∀ a ∈ Vg, ∀ x : SF.core.carrier,
                            J a = (FF.embedding x : E4) → x ∈ WF) ∧
                          (∀ a ∈ Vg, ∀ x : w.surface.core.carrier,
                            J a = v.embedding x → x ∈ WS) ∧
                          (∀ p ∈ Vg, Function.Bijective
                            (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                              𝓘(ℝ, E4) J p)) ∧
                        ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ τ < epsF ∧ τ < epsS ∧
                          ∃ c : ℝ → ℝ × ℝ,
                            ContDiff ℝ ∞ c ∧
                            Function.Injective c ∧
                            (∀ r : ℝ, 0 ≤ (c r).1 ∧ (c r).1 < τ ∧
                              0 ≤ (c r).2 ∧ (c r).2 < τ) ∧
                            (∀ r : ℝ, 0 < (c r).1 + (c r).2) ∧
                            (∀ r : ℝ, r ≤ -1 → (c r).1 = 0) ∧
                            (∀ r : ℝ, 1 ≤ r → (c r).2 = 0) ∧
                            (∀ r : ℝ, deriv c r ≠ 0) ∧
                            (∀ r : ℝ, (c r).1 = 0 ↔ r ≤ -1) ∧
                            (∀ r : ℝ, (c r).2 = 0 ↔ 1 ≤ r) ∧
                            (∀ r : ℝ, -1 < r → 0 < deriv (fun s : ℝ => (c s).1) r) ∧
                            (∀ r : ℝ, r < 1 → deriv (fun s : ℝ => (c s).2) r < 0) ∧
                            ∃ (cF : ℝ → IF) (cS : ℝ → IS),
                              (∀ r : ℝ, (cF r).val = (c r).1) ∧
                              (∀ r : ℝ, (cS r).val = (c r).2) ∧
                              ∀ (z : Circle) (r u : ℝ), |u| ≤ τ →
                                (z, (u, (cF r, cS r))) ∈ Vg ∧
                                Function.Bijective
                                  (mfderiv ((𝓡 1).prod
                                    ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                                    𝓘(ℝ, E4) J (z, (u, (cF r, cS r))))
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, halign, B, hcols, hBsmooth, hrest⟩ :=
    original_slice_joint_collar_immersion_neighborhood m hm h2 w
  refine ⟨Kprime, v, e, halign, B, hcols, hBsmooth, ?_⟩
  intro epsF epsS
  have hF : 0 < epsF := (collarWidth_spec fF bcF).1
  have hS : 0 < epsS := (collarWidth_spec fS bcS).1
  let _ : Fact (0 < epsF) := ⟨hF⟩
  let _ : Fact (0 < epsS) := ⟨hS⟩
  intro IF IS zeroF zeroS qF qS CF CS q N AF AS J
  obtain ⟨hJ, hfaceF, hfaceS, hseam, hend, U, hU, hseamU, hinj,
    δ, hδ, hδF, hδS, hbox⟩ := hrest
  refine ⟨hJ, hfaceF, hfaceS, hseam, hend, U, hU, hseamU, hinj,
    δ, hδ, hδF, hδS, ?_⟩
  intro Tδ
  obtain ⟨hcompact, hTU, hTembed, hArest⟩ := hbox
  refine ⟨hcompact, hTU, hTembed, ?_⟩
  intro Aδ
  obtain ⟨hAopen, hseamA, hAT, hAembed, V, hV, hseamV, hVA, hbijV⟩ := hArest
  refine ⟨hAopen, hseamA, hAT, hAembed, V, hV, hseamV, hVA, hbijV, ?_⟩
  intro WF WS
  let D := Circle × (ℝ × (IF × IS))
  let s : Circle → D := fun z => (z, (0, (zeroF, zeroS)))
  let iF : SF.core.carrier → E4 := fun x => (FF.embedding x : E4)
  let iS : w.surface.core.carrier → E4 := fun x => v.embedding x
  let bF : Circle → SF.core.carrier := fun z => (qF z).val
  let bS : Circle → w.surface.core.carrier := fun z => (qS z).val
  have hiF : Continuous iF :=
    continuous_subtype_val.comp FF.embedding.contMDiff.continuous
  have hiFinj : Function.Injective iF := by
    intro x y hxy
    exact FF.embedding.isEmbedding.injective (Subtype.ext hxy)
  have hiS : Continuous iS := v.embedding.contMDiff.continuous
  have hiSinj : Function.Injective iS := v.embedding.isEmbedding.injective
  have hWF : IsOpen WF := isOpen_lt continuous_const fF.contMDiff.continuous
  have hWS : IsOpen WS := isOpen_lt continuous_const fS.contMDiff.continuous
  have hbF (z : Circle) : bF z ∈ WF := by
    change 1 - δ < fF (qF z).val
    rw [bcF.1 (qF z).val (qF z).property]
    linarith
  have hbS (z : Circle) : bS z ∈ WS := by
    change 1 - δ < fS (qS z).val
    rw [bcS.1 (qS z).val (qS z).property]
    linarith
  have hseamF (z : Circle) : J (s z) = iF (bF z) := by
    have h := hfaceF z zeroF
    change J (z, (0, (zeroF, zeroS))) =
      (FF.embedding (curve fF bcF (qF z, 0)) : E4) at h
    rw [curve_zero] at h
    exact h
  have hseamS (z : Circle) : J (s z) = iS (bS z) := by
    have h := hfaceS z zeroS
    change J (z, (0, (zeroF, zeroS))) =
      v.embedding (curve fS bcS (qS z, 0)) at h
    rw [curve_zero] at h
    exact h
  obtain ⟨VF, hVF, hVFV, hseamVF, hcaptureF⟩ :=
    compact_embedding_open_source_capture iF hiF hiFinj J hJ.continuous
      s bF WF hWF hbF hseamF V hV hseamV
  obtain ⟨Vg, hVg, hVgVF, hseamVg, hcaptureS⟩ :=
    compact_embedding_open_source_capture iS hiS hiSinj J hJ.continuous
      s bS WS hWS hbS hseamS VF hVF hseamVF
  have hVgV : Vg ⊆ V := hVgVF.trans hVFV
  have hcaptureF' : ∀ a ∈ Vg, ∀ x : SF.core.carrier,
      J a = (FF.embedding x : E4) → x ∈ WF := by
    intro a ha x hax
    exact hcaptureF a (hVgVF ha) x hax
  have hbijVg : ∀ p ∈ Vg, Function.Bijective
      (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
        𝓘(ℝ, E4) J p) := by
    intro p hp
    exact hbijV p (hVgV hp)
  refine ⟨Vg, hVg, hseamVg, hVgV, hcaptureF', hcaptureS, hbijVg, ?_⟩
  obtain ⟨τ, hτ, hτδ, hτF, hτS, hsmall⟩ :=
    uniform_closed_box_in_open_seam epsF epsS δ hF hS hδ Vg hVg hseamVg
  obtain ⟨c, hcSmooth, hcInj, hcBounds, hcSum, hcFirstZero, hcSecondZero, hcDeriv,
    hcFirstZeroIff, hcSecondZeroIff, hcFirstDerivPos, hcSecondDerivNeg⟩ :=
    exists_small_oriented_axis_exact_smooth_quadrant_rounding_profile τ hτ
  let cF : ℝ → IF := fun r =>
    ⟨(c r).1, (hcBounds r).1, (lt_trans (hcBounds r).2.1 hτF).le⟩
  let cS : ℝ → IS := fun r =>
    ⟨(c r).2, (hcBounds r).2.2.1, (lt_trans (hcBounds r).2.2.2 hτS).le⟩
  refine ⟨τ, hτ, hτδ, hτF, hτS, c, hcSmooth, hcInj, hcBounds, hcSum,
    hcFirstZero, hcSecondZero, hcDeriv, hcFirstZeroIff, hcSecondZeroIff,
    hcFirstDerivPos, hcSecondDerivNeg, cF, cS, ?_, ?_, ?_⟩
  · intro r
    rfl
  · intro r
    rfl
  · intro z r u hu
    have hpVg : (z, (u, (cF r, cS r))) ∈ Vg := by
      apply hsmall
      exact ⟨hu, (hcBounds r).2.1.le, (hcBounds r).2.2.2.le⟩
    exact ⟨hpVg, hbijVg (z, (u, (cF r, cS r))) hpVg⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedOrientedAxisExactRoundingProfilePlacement
