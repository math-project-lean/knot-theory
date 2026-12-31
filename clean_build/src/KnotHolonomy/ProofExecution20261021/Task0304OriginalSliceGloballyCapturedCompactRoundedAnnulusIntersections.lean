import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedOrientedAxisExactRoundingProfilePlacement
import KnotHolonomy.ProofExecution20261021.Task0304NativeRoundedCylinderImmersion
import KnotHolonomy.ProofExecution20261021.Task0304NativeCompactRoundedAnnulus
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSmallCollarCurveCoordinates

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedCompactRoundedAnnulusIntersections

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
open Task0304OriginalSliceGloballyCapturedOrientedAxisExactRoundingProfilePlacement
open Task0304NativeRoundedCylinderImmersion
open Task0304NativeCompactRoundedAnnulus
open Task0304OriginalSmallCollarCurveCoordinates

theorem original_slice_globally_captured_compact_rounded_annulus_intersections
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
                              (∀ (z : Circle) (r u : ℝ), |u| ≤ τ →
                                (z, (u, (cF r, cS r))) ∈ Vg ∧
                                Function.Bijective
                                  (mfderiv ((𝓡 1).prod
                                    ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                                    𝓘(ℝ, E4) J (z, (u, (cF r, cS r))))) ∧
                              let H : Circle × ℝ → E4 := fun p =>
                                J (p.1, (0, (cF p.2, cS p.2)))
                              ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H ∧
                                Function.Injective H ∧
                                (∀ p : Circle × ℝ,
                                  Function.Injective
                                    (mfderiv ((𝓡 1).prod (𝓘(ℝ)))
                                      𝓘(ℝ, E4) H p)) ∧
                                letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
                                let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
                                let F : A → E4 := fun p => H (p.1, p.2.val)
                                let minusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
                                  ⟨-1, le_rfl, by norm_num⟩
                                let plusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
                                  ⟨1, by norm_num, le_rfl⟩
                                IsCompact (Set.univ : Set A) ∧
                                  ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞ F ∧
                                  Topology.IsEmbedding F ∧
                                  (∀ p : A, Function.Injective
                                    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) F p)) ∧
                                  (∀ z : Circle,
                                    F (z, minusEndpoint) = CS z (cS (-1)).val) ∧
                                  (∀ z : Circle,
                                    F (z, plusEndpoint) = CF z (cF 1).val) ∧
                                  0 < (cS (-1)).val ∧ 0 < (cF 1).val ∧
                                  (∀ (z : Circle) (r : ↥(Set.Icc (-1 : ℝ) 1))
                                    (p : w.surface.core.carrier),
                                    F (z, r) = v.embedding p ↔
                                      r.val = -1 ∧
                                      p = curve fS bcS (qS z, (cS (-1)).val)) ∧
                                  (∀ (z : Circle) (r : ↥(Set.Icc (-1 : ℝ) 1))
                                    (p : SF.core.carrier),
                                    F (z, r) = (FF.embedding p : E4) ↔
                                      r.val = 1 ∧
                                      p = curve fF bcF (qF z, (cF 1).val))
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, halign, B, hcols, hBsmooth, hrest⟩ :=
    original_slice_globally_captured_oriented_axis_exact_rounding_profile_placement
      m hm h2 w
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
  obtain ⟨hAopen, hseamA, hAT, hAembed, V, hV, hseamV, hVA, hbijV,
    hglobal⟩ := hArest
  refine ⟨hAopen, hseamA, hAT, hAembed, V, hV, hseamV, hVA, hbijV, ?_⟩
  intro WF WS
  obtain ⟨Vg, hVg, hseamVg, hVgV, hcaptureF, hcaptureS, hbijVg,
    τ, hτ, hτδ, hτF, hτS, c, hcSmooth, hcInj, hcBounds, hcSum,
    hcFirstZero, hcSecondZero, hcDeriv, hcFirstZeroIff, hcSecondZeroIff,
    hcFirstDerivPos, hcSecondDerivNeg, cF, cS, hcF, hcS, hplace⟩ := hglobal
  refine ⟨Vg, hVg, hseamVg, hVgV, hcaptureF, hcaptureS, hbijVg,
    τ, hτ, hτδ, hτF, hτS, c, hcSmooth, hcInj, hcBounds, hcSum,
    hcFirstZero, hcSecondZero, hcDeriv, hcFirstZeroIff, hcSecondZeroIff,
    hcFirstDerivPos, hcSecondDerivNeg, cF, cS, hcF, hcS, hplace, ?_⟩
  intro H
  let ID := (𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1)))
  let cbar : ℝ → ℝ × ℝ := fun r => ((cF r).val, (cS r).val)
  have hcbar : cbar = c := by
    funext r
    apply Prod.ext
    · exact hcF r
    · exact hcS r
  have hbarSmooth : ContDiff ℝ ∞ cbar := hcbar.symm ▸ hcSmooth
  have hbarInj : Function.Injective cbar := hcbar.symm ▸ hcInj
  have hbarDeriv : ∀ r : ℝ, deriv cbar r ≠ 0 := hcbar.symm ▸ hcDeriv
  let Gamma : Circle × ℝ → Circle × (ℝ × (IF × IS)) :=
    fun p => (p.1, (0, (cF p.2, cS p.2)))
  have hzero : |(0 : ℝ)| ≤ τ := by
    simpa only [abs_zero] using hτ.le
  have hGammaVg (p : Circle × ℝ) : Gamma p ∈ Vg :=
    (hplace p.1 p.2 0 hzero).1
  have hGammaA (p : Circle × ℝ) : Gamma p ∈ Aδ :=
    hVA (hVgV (hGammaVg p))
  have hGammaU (p : Circle × ℝ) : Gamma p ∈ U :=
    hTU (hAT (hGammaA p))
  have hGammaBij (p : Circle × ℝ) :
      Function.Bijective (mfderiv ID 𝓘(ℝ, E4) J (Gamma p)) :=
    (hplace p.1 p.2 0 hzero).2
  obtain ⟨hHsmooth, hHinj, hHDinj⟩ :=
    native_rounded_cylinder_immersion epsF epsS cF cS J U
      hbarSmooth hbarInj hbarDeriv hJ hinj hGammaU hGammaBij
  refine ⟨hHsmooth, hHinj, hHDinj, ?_⟩
  let _ : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  intro A F minusEndpoint plusEndpoint
  have hAcompact : IsCompact (Set.univ : Set A) := isCompact_univ
  obtain ⟨hFsmooth, hFembed, hFDinj⟩ :=
    native_compact_rounded_annulus_embedding H hHsmooth hHinj hHDinj
  have hFzero : cF (-1) = zeroF := by
    apply Subtype.ext
    change (cF (-1)).val = 0
    rw [hcF (-1)]
    exact hcFirstZero (-1) le_rfl
  have hSzero : cS 1 = zeroS := by
    apply Subtype.ext
    change (cS 1).val = 0
    rw [hcS 1]
    exact hcSecondZero 1 le_rfl
  have hminus (z : Circle) : F (z, minusEndpoint) = CS z (cS (-1)).val := by
    change J (z, (0, (cF (-1), cS (-1)))) = CS z (cS (-1)).val
    rw [hFzero]
    exact hfaceS z (cS (-1))
  have hplus (z : Circle) : F (z, plusEndpoint) = CF z (cF 1).val := by
    change J (z, (0, (cF 1, cS 1))) = CF z (cF 1).val
    rw [hSzero]
    exact hfaceF z (cF 1)
  have hposS : 0 < (cS (-1)).val := by
    rw [hcS (-1)]
    have hp := hcSum (-1)
    rw [hcFirstZero (-1) le_rfl, zero_add] at hp
    exact hp
  have hposF : 0 < (cF 1).val := by
    rw [hcF 1]
    have hp := hcSum 1
    rw [hcSecondZero 1 le_rfl, add_zero] at hp
    exact hp
  obtain ⟨_hWFopen, hcoordF⟩ :=
    original_surface_small_collar_curve_coordinates SF δ hδ hδF
  obtain ⟨_hWSopen, hcoordS⟩ :=
    original_surface_small_collar_curve_coordinates w.surface δ hδ hδS
  let qS0 : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
    ⟨w.surface.boundary.map z, by
      rw [← w.surface.boundary.wholeBoundary]
      exact ⟨z, rfl⟩⟩
  refine ⟨hAcompact, hFsmooth, hFembed, hFDinj,
    hminus, hplus, hposS, hposF, ?_, ?_⟩
  · intro z r p
    constructor
    · intro heq
      have himage : J (Gamma (z, r.val)) = v.embedding p := heq
      have hpW : p ∈ WS :=
        hcaptureS (Gamma (z, r.val)) (hGammaVg (z, r.val)) p himage
      obtain ⟨z0, t, ht, hp⟩ := hcoordS p hpW
      change p = curve fS bcS (qS0 z0, t.val) at hp
      let zS : Circle := e.symm z0
      have hclock : qS zS = qS0 z0 := by
        apply Subtype.ext
        change w.surface.boundary.map (e (e.symm z0)) =
          w.surface.boundary.map z0
        rw [e.apply_symm_apply]
      have hpS : p = curve fS bcS (qS zS, t.val) := by
        simpa only [hclock] using hp
      have hfaceA : (zS, (0, (zeroF, t))) ∈ Aδ := by
        change |(0 : ℝ)| < δ ∧ 0 < δ ∧ t.val < δ
        exact ⟨by simpa only [abs_zero] using hδ, hδ, ht⟩
      have hcompare : J (Gamma (z, r.val)) = J (zS, (0, (zeroF, t))) := by
        calc
          J (Gamma (z, r.val)) = v.embedding p := himage
          _ = v.embedding (curve fS bcS (qS zS, t.val)) :=
            congrArg (fun x => v.embedding x) hpS
          _ = J (zS, (0, (zeroF, t))) := (hfaceS zS t).symm
      have hpoint := hinj (hGammaU (z, r.val)) (hTU (hAT hfaceA)) hcompare
      have hz : z = zS := congrArg Prod.fst hpoint
      have hfirst : (cF r.val).val = 0 :=
        congrArg (fun a : Circle × (ℝ × (IF × IS)) => a.2.2.1.val) hpoint
      have htime : (cS r.val).val = t.val :=
        congrArg (fun a : Circle × (ℝ × (IF × IS)) => a.2.2.2.val) hpoint
      have hfirstc : (c r.val).1 = 0 := (hcF r.val).symm.trans hfirst
      have hr : r.val = -1 :=
        le_antisymm ((hcFirstZeroIff r.val).mp hfirstc) r.property.1
      have htimeEndpoint : t.val = (cS (-1)).val := by
        calc
          t.val = (cS r.val).val := htime.symm
          _ = (cS (-1)).val := congrArg (fun u : ℝ => (cS u).val) hr
      rw [← hz, htimeEndpoint] at hpS
      exact ⟨hr, hpS⟩
    · rintro ⟨hr, hp⟩
      have hparam : r = minusEndpoint := Subtype.ext hr
      calc
        F (z, r) = F (z, minusEndpoint) := congrArg (fun t => F (z, t)) hparam
        _ = CS z (cS (-1)).val := hminus z
        _ = v.embedding p := congrArg (fun x => v.embedding x) hp.symm
  · intro z r p
    constructor
    · intro heq
      have himage : J (Gamma (z, r.val)) = (FF.embedding p : E4) := heq
      have hpW : p ∈ WF :=
        hcaptureF (Gamma (z, r.val)) (hGammaVg (z, r.val)) p himage
      obtain ⟨zF, t, ht, hp⟩ := hcoordF p hpW
      change p = curve fF bcF (qF zF, t.val) at hp
      have hfaceA : (zF, (0, (t, zeroS))) ∈ Aδ := by
        change |(0 : ℝ)| < δ ∧ t.val < δ ∧ 0 < δ
        exact ⟨by simpa only [abs_zero] using hδ, ht, hδ⟩
      have hcompare : J (Gamma (z, r.val)) = J (zF, (0, (t, zeroS))) := by
        calc
          J (Gamma (z, r.val)) = (FF.embedding p : E4) := himage
          _ = (FF.embedding (curve fF bcF (qF zF, t.val)) : E4) :=
            congrArg (fun x => (FF.embedding x : E4)) hp
          _ = J (zF, (0, (t, zeroS))) := (hfaceF zF t).symm
      have hpoint := hinj (hGammaU (z, r.val)) (hTU (hAT hfaceA)) hcompare
      have hz : z = zF := congrArg Prod.fst hpoint
      have hsecond : (cS r.val).val = 0 :=
        congrArg (fun a : Circle × (ℝ × (IF × IS)) => a.2.2.2.val) hpoint
      have htime : (cF r.val).val = t.val :=
        congrArg (fun a : Circle × (ℝ × (IF × IS)) => a.2.2.1.val) hpoint
      have hsecondc : (c r.val).2 = 0 := (hcS r.val).symm.trans hsecond
      have hr : r.val = 1 :=
        le_antisymm r.property.2 ((hcSecondZeroIff r.val).mp hsecondc)
      have htimeEndpoint : t.val = (cF 1).val := by
        calc
          t.val = (cF r.val).val := htime.symm
          _ = (cF 1).val := congrArg (fun u : ℝ => (cF u).val) hr
      rw [← hz, htimeEndpoint] at hp
      exact ⟨hr, hp⟩
    · rintro ⟨hr, hp⟩
      have hparam : r = plusEndpoint := Subtype.ext hr
      calc
        F (z, r) = F (z, plusEndpoint) := congrArg (fun t => F (z, t)) hparam
        _ = CF z (cF 1).val := hplus z
        _ = (FF.embedding p : E4) :=
          congrArg (fun x => (FF.embedding x : E4)) hp.symm

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedCompactRoundedAnnulusIntersections
