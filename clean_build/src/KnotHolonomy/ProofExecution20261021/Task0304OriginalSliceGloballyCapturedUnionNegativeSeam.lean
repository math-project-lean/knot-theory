import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedCompactRoundedAnnulusIntersections
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceRoundingHalfChartConnection
import KnotHolonomy.ProofExecution20261021.Task0304OriginalRetainedSurfaceImagesDisjoint
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Compact

noncomputable section
open scoped Manifold ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionNegativeSeam

open Set Function _root_.Topology Manifold IsManifold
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
open Task0304OriginalSliceGloballyCapturedCompactRoundedAnnulusIntersections
open Task0304OriginalSliceRoundingHalfChartConnection
open Task0304OriginalRetainedSurfaceImagesDisjoint

private theorem negative_seam_ambient_isEmbedding
    (T V : TopologicalSpace.Opens ℝ)
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞)
    (hV : (V : Set ℝ) ⊆ Ioo (-2 : ℝ) 0)
    (H : Circle × ℝ → E4) (hH : Continuous H) (hHinj : Function.Injective H) :
    Topology.IsEmbedding (fun p : Circle × ↥T => H (p.1, (rho p.2 : ℝ))) := by
  let j : Circle × ↥(Icc (-2 : ℝ) 0) → Circle × ℝ :=
    Prod.map id Subtype.val
  have hj : Topology.IsEmbedding j :=
    Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
  have hc : Topology.IsEmbedding (H ∘ j) :=
    ((hH.comp hj.continuous).isClosedEmbedding
      (hHinj.comp hj.injective)).isEmbedding
  have hVI : (V : Set ℝ) ⊆ Icc (-2 : ℝ) 0 :=
    fun x hx => ⟨(hV hx).1.le, (hV hx).2.le⟩
  let i : ↥V → ↥(Icc (-2 : ℝ) 0) := Set.inclusion hVI
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.inclusion hVI
  change Topology.IsEmbedding
    ((H ∘ j) ∘ Prod.map (id : Circle → Circle) (i ∘ rho.toHomeomorph))
  exact hc.comp
    (Topology.IsEmbedding.id.prodMap (hi.comp rho.toHomeomorph.isEmbedding))

private theorem actual_union_isOpen_range
    {X Y A P Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [TopologicalSpace Z]
    [CompactSpace X] [CompactSpace Y] [CompactSpace A] [T2Space Z]
    (RF : Set X) (RS : Set Y) (hRF : IsClosed RF) (hRS : IsClosed RS)
    (iF : X → Z) (F : A → Z) (iS : Y → Z)
    (hiF : Continuous iF) (hF : Continuous F) (hiS : Continuous iS)
    (G : P → Z) (hG : ∀ p, G p ∈ (iF '' RF ∪ range F) ∪ iS '' RS)
    (V : A → Prop) (W : ↥RS → Prop)
    (hV : IsOpen {p : A | V p}) (hW : IsOpen {p : ↥RS | W p})
    (hRFmiss : ∀ p : ↥RF, iF p.val ∉ range G)
    (hFA : ∀ p : A, F p ∈ range G ↔ V p)
    (hRSimage : ∀ p : ↥RS, iS p.val ∈ range G ↔ W p) :
    IsOpen (range (fun p =>
      (⟨G p, hG p⟩ : ↥((iF '' RF ∪ range F) ∪ iS '' RS)))) := by
  let K : Set Z := (iF '' RF ∪ range F) ∪ iS '' RS
  let _ : CompactSpace ↥RF := isCompact_iff_compactSpace.mp hRF.isCompact
  let _ : CompactSpace ↥RS := isCompact_iff_compactSpace.mp hRS.isCompact
  let q0 : ↥RF ⊕ (A ⊕ ↥RS) → Z :=
    Sum.elim (fun p : ↥RF => iF p.val)
      (Sum.elim F (fun p : ↥RS => iS p.val))
  have hq0mem : ∀ d, q0 d ∈ K := by
    intro d
    cases d with
    | inl r => exact Or.inl (Or.inl ⟨r.val, r.property, rfl⟩)
    | inr d =>
        cases d with
        | inl a => exact Or.inl (Or.inr ⟨a, rfl⟩)
        | inr s => exact Or.inr ⟨s.val, s.property, rfl⟩
  let q : ↥RF ⊕ (A ⊕ ↥RS) → ↥K := fun d => ⟨q0 d, hq0mem d⟩
  have hqcont : Continuous q :=
    ((hiF.comp continuous_subtype_val).sumElim
      (hF.sumElim (hiS.comp continuous_subtype_val))).subtype_mk hq0mem
  have hqsurj : Function.Surjective q := by
    intro z
    rcases z.property with (⟨x, hx, h⟩ | ⟨a, h⟩) | ⟨y, hy, h⟩
    · exact ⟨Sum.inl ⟨x, hx⟩, Subtype.ext h⟩
    · exact ⟨Sum.inr (Sum.inl a), Subtype.ext h⟩
    · exact ⟨Sum.inr (Sum.inr ⟨y, hy⟩), Subtype.ext h⟩
  have hquot : Topology.IsQuotientMap q :=
    Topology.IsQuotientMap.of_surjective_continuous hqsurj hqcont
  let O : Set ↥K := range (fun p => (⟨G p, hG p⟩ : ↥K))
  have hO (z : ↥K) : z ∈ O ↔ z.val ∈ range G := by
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, congrArg Subtype.val hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, Subtype.ext hp⟩
  have hpreRF :
      (Sum.inl ⁻¹' (q ⁻¹' O) : Set ↥RF) = ∅ := by
    ext p
    constructor
    · intro hp
      exact hRFmiss p ((hO _).mp hp)
    · intro hp
      exact False.elim hp
  have hpreA :
      (Sum.inl ⁻¹' (Sum.inr ⁻¹' (q ⁻¹' O)) : Set A) = {p : A | V p} := by
    ext p
    exact (hO (q (Sum.inr (Sum.inl p)))).trans (hFA p)
  have hpreRS :
      (Sum.inr ⁻¹' (Sum.inr ⁻¹' (q ⁻¹' O)) : Set ↥RS) = {p : ↥RS | W p} := by
    ext p
    exact (hO (q (Sum.inr (Sum.inr p)))).trans (hRSimage p)
  change IsOpen O
  apply hquot.isCoinducing.isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  constructor
  · rw [hpreRF]
    exact isOpen_empty
  · apply isOpen_sum_iff.mpr
    constructor
    · rw [hpreA]
      exact hV
    · rw [hpreRS]
      exact hW

theorem original_slice_globally_captured_union_negative_seam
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
                                      p = curve fF bcF (qF z, (cF 1).val)) ∧
                                  (let aS := (cS (-1)).val
                                   let aF := (cF 1).val
                                   let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
                                   let RS : Set w.surface.core.carrier := {p | fS p ≤ 1 - aS}
                                   let iF : SF.core.carrier → E4 := fun p => (FF.embedding p : E4)
                                   let iS : w.surface.core.carrier → E4 := fun p => v.embedding p
                                   let K : Set E4 := (iF '' RF ∪ Set.range F) ∪ iS '' RS
                                   ∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < aS ∧ eta0 < epsS - aS ∧
                                     let T0 : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta0) eta0, isOpen_Ioo⟩
                                     let U0 : TopologicalSpace.Opens w.surface.core.carrier :=
                                       ⟨{p | |(1 - fS p) - aS| < eta0},
                                         isOpen_lt (((continuous_const.sub fS.contMDiff.continuous).sub continuous_const).abs) continuous_const⟩
                                     ∃ D : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel (Circle × ↥T0) ↥U0 ∞,
                                       (∀ p : Circle × ↥T0, (D p).val = curve fS bcS (qS p.1, aS + p.2.val)) ∧
                                       (∀ p : Circle × ↥T0, fS (D p).val = 1 - (aS + p.2.val)) ∧
                                       (∀ p : Circle × ↥T0, fS (D p).val ≤ 1 - aS ↔ 0 ≤ p.2.val) ∧
                                       ∃ (eta : ℝ) (heta : 0 < eta) (hetaeta0 : eta < eta0),
                                         ∃ V : TopologicalSpace.Opens ℝ, (-1 : ℝ) ∈ V ∧
                                           (V : Set ℝ) ⊆ Set.Ioo (-2 : ℝ) 0 ∧
                                           let T : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩
                                           ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
                                             (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = -1 ∧
                                             (∀ s : ↥T, (cS (rho s)).val = aS + s.val) ∧
                                             (∀ s : ↥T, (s.val ≤ 0 ↔ (-1 : ℝ) ≤ (rho s : ℝ)) ∧
                                               (0 ≤ s.val ↔ (rho s : ℝ) ≤ -1)) ∧
                                             let lift : ↥T → ↥T0 := fun s => ⟨s.val, by
                                               obtain ⟨hslo, hshi⟩ := s.property
                                               constructor <;> linarith⟩
                                             let G : Circle × ↥T → E4 := fun p => H (p.1, (rho p.2 : ℝ))
                                             ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ G ∧
                                               Function.Injective G ∧
                                               (∀ p : Circle × ↥T, Function.Injective
                                                 (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) G p)) ∧
                                               (∀ p : Circle × ↥T, 0 ≤ p.2.val →
                                                 G p = iS (D (p.1, lift p.2)).val) ∧
                                               (∀ p : Circle × ↥T, p.2.val ≤ 0 →
                                                 ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rho p.2 : ℝ) ∧ G p = F (p.1, r)) ∧
                                               ∃ hmem : ∀ p : Circle × ↥T, G p ∈ K,
                                                 Topology.IsOpenEmbedding (fun p : Circle × ↥T => (⟨G p, hmem p⟩ : ↥K)) ∧
                                                 (∀ p : ↥RF, iF p.val ∉ Set.range G) ∧
                                                 (∀ p : A, F p ∈ Set.range G ↔ p.2.val ∈ (V : Set ℝ)) ∧
                                                 (∀ p : ↥RS, iS p.val ∈ Set.range G ↔ 1 - aS - eta < fS p.val))
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, halign, B, hcols, hBsmooth, hrest⟩ :=
    original_slice_globally_captured_compact_rounded_annulus_intersections m hm h2 w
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
  obtain ⟨hAopen, hseamA, hAT, hAembed, V0, hV0, hseamV0, hV0A, hbijV0,
    hglobal⟩ := hArest
  refine ⟨hAopen, hseamA, hAT, hAembed, V0, hV0, hseamV0, hV0A, hbijV0, ?_⟩
  intro WF WS
  obtain ⟨Vg, hVg, hseamVg, hVgV0, hcaptureF, hcaptureS, hbijVg,
    τ, hτ, hτδ, hτF, hτS, c, hcSmooth, hcInj, hcBounds, hcSum,
    hcFirstZero, hcSecondZero, hcDeriv, hcFirstZeroIff, hcSecondZeroIff,
    hcFirstDerivPos, hcSecondDerivNeg, cF, cS, hcF, hcS, hplace, hHrest⟩ := hglobal
  refine ⟨Vg, hVg, hseamVg, hVgV0, hcaptureF, hcaptureS, hbijVg,
    τ, hτ, hτδ, hτF, hτS, c, hcSmooth, hcInj, hcBounds, hcSum,
    hcFirstZero, hcSecondZero, hcDeriv, hcFirstZeroIff, hcSecondZeroIff,
    hcFirstDerivPos, hcSecondDerivNeg, cF, cS, hcF, hcS, hplace, ?_⟩
  intro H
  obtain ⟨hHsmooth, hHinj, hHDinj, hAnnrest⟩ := hHrest
  refine ⟨hHsmooth, hHinj, hHDinj, ?_⟩
  let _ : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  intro A F minusEndpoint plusEndpoint
  obtain ⟨hAcompact, hFsmooth, hFembed, hFDinj, hminus, hplus,
    hposS, hposF, hinterS, hinterF⟩ := hAnnrest
  refine ⟨hAcompact, hFsmooth, hFembed, hFDinj, hminus, hplus,
    hposS, hposF, hinterS, hinterF, ?_⟩
  intro aS aF RF RS iF iS K
  have haS : 0 < aS := hposS
  have haF : 0 < aF := hposF
  have haSeps : aS < epsS := by
    change (cS (-1)).val < epsS
    rw [hcS (-1)]
    exact lt_trans (hcBounds (-1)).2.2.2 hτS
  have hcSecondDeriv : deriv (fun r : ℝ => (c r).2) (-1) < 0 :=
    hcSecondDerivNeg (-1) (by norm_num)
  obtain ⟨eta0, heta0, heta0a, heta0eps, D, hD, hDvalue, hDretained,
    eta, heta, hetaeta0, V, hnegV, hVwindow, rho, hzero, hrho, horder, hGrest⟩ :=
    original_surface_rounding_halfchart_connection w.surface e v.embedding
      epsF hF c hcSmooth hcFirstZero hcSecondDeriv
      cF cS hcF hcS J hfaceS hHsmooth hHinj hHDinj haS haSeps
  refine ⟨eta0, heta0, heta0a, heta0eps, D, hD, hDvalue, hDretained,
    eta, heta, hetaeta0, V, hnegV, hVwindow, rho, hzero, hrho, horder, ?_⟩
  intro lift G
  obtain ⟨hGsmooth, hGinj, hGDinj, hGpos, hGneg⟩ := hGrest
  have hSinj : Function.Injective iS := v.embedding.isEmbedding.injective
  have hdisjoint : Disjoint (iF '' RF) (iS '' RS) :=
    original_retained_surface_images_disjoint SF w.surface _ Kprime FF v aF aS haF haS
  have hmem : ∀ p, G p ∈ K := by
    intro p
    by_cases hs : 0 ≤ p.2.val
    · refine Or.inr ⟨(D (p.1, lift p.2)).val, ?_, (hGpos p hs).symm⟩
      exact (hDretained (p.1, lift p.2)).mpr hs
    · have hsle : p.2.val ≤ 0 := (lt_of_not_ge hs).le
      obtain ⟨r, _hr, hGr⟩ := hGneg p hsle
      exact Or.inl (Or.inr ⟨(p.1, r), hGr.symm⟩)
  have hNoF (p : ↥RF) : iF p.val ∉ range G := by
    rintro ⟨⟨z, s⟩, hGp⟩
    by_cases hs : 0 ≤ s.val
    · have hret : (D (z, lift s)).val ∈ RS :=
        (hDretained (z, lift s)).mpr hs
      have hmF : iF p.val ∈ iF '' RF := ⟨p.val, p.property, rfl⟩
      have hmS : iF p.val ∈ iS '' RS :=
        ⟨(D (z, lift s)).val, hret, (hGpos (z, s) hs).symm.trans hGp⟩
      exact Set.disjoint_left.mp hdisjoint hmF hmS
    · obtain ⟨r, hr, hGr⟩ := hGneg (z, s) (lt_of_not_ge hs).le
      have hrone : r.val = 1 :=
        ((hinterF z r p.val).mp (hGr.symm.trans hGp)).1
      have hrneg : r.val < 0 := by
        rw [hr]
        exact (hVwindow (rho s).property).2
      rw [hrone] at hrneg
      norm_num at hrneg
  have hAnnPre (p : A) : F p ∈ range G ↔ p.2.val ∈ (V : Set ℝ) := by
    constructor
    · rintro ⟨⟨z, s⟩, hGp⟩
      change H (z, (rho s : ℝ)) = H (p.1, p.2.val) at hGp
      have htime : (rho s : ℝ) = p.2.val := congrArg Prod.snd (hHinj hGp)
      rw [← htime]
      exact (rho s).property
    · intro hpV
      let rV : ↥V := ⟨p.2.val, hpV⟩
      let s := rho.symm rV
      have hrhos : (rho s : ℝ) = p.2.val :=
        congrArg Subtype.val (rho.apply_symm_apply rV)
      refine ⟨(p.1, s), ?_⟩
      change H (p.1, (rho s : ℝ)) = H (p.1, p.2.val)
      rw [hrhos]
  have hSPre (p : ↥RS) : iS p.val ∈ range G ↔ 1 - aS - eta < fS p.val := by
    constructor
    · rintro ⟨⟨z, s⟩, hGp⟩
      have hs : 0 ≤ s.val := by
        by_contra hn
        have hsneg : s.val < 0 := lt_of_not_ge hn
        obtain ⟨r, hr, hGr⟩ := hGneg (z, s) hsneg.le
        have hrminus : r.val = -1 :=
          ((hinterS z r p.val).mp (hGr.symm.trans hGp)).1
        have hRho : (rho s : ℝ) = -1 := hr.symm.trans hrminus
        have hv := hrho s
        rw [hRho] at hv
        change aS = aS + s.val at hv
        linarith
      have hDp := hSinj ((hGpos (z, s) hs).symm.trans hGp)
      have hv := hDvalue (z, lift s)
      rw [hDp] at hv
      change fS p.val = 1 - (aS + s.val) at hv
      have hsupper := s.property.2
      linarith
    · intro hlo
      have hp : fS p.val ≤ 1 - aS := p.property
      let p0 : ↥(⟨{p | |(1 - fS p) - aS| < eta0},
          isOpen_lt (((continuous_const.sub fS.contMDiff.continuous).sub
            continuous_const).abs) continuous_const⟩ : TopologicalSpace.Opens w.surface.core.carrier) :=
        ⟨p.val, by
          change |(1 - fS p.val) - aS| < eta0
          rw [abs_of_nonneg (by linarith : 0 ≤ (1 - fS p.val) - aS)]
          linarith⟩
      let d := D.symm p0
      have hDp : (D d).val = p.val :=
        congrArg Subtype.val (D.apply_symm_apply p0)
      have hv := hDvalue d
      rw [hDp] at hv
      let s : ↥(⟨Ioo (-eta) eta, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
        ⟨d.2.val, by
          change -eta < d.2.val ∧ d.2.val < eta
          constructor <;> linarith⟩
      have hs : 0 ≤ s.val := by
        change 0 ≤ d.2.val
        linarith
      have hpair : (d.1, lift s) = d := Prod.ext rfl (Subtype.ext rfl)
      refine ⟨(d.1, s), ?_⟩
      calc
        G (d.1, s) = iS (D (d.1, lift s)).val := hGpos (d.1, s) hs
        _ = iS p.val := congrArg iS (by rw [hpair, hDp])
  have hRFclosed : IsClosed RF := isClosed_le fF.contMDiff.continuous continuous_const
  have hRSclosed : IsClosed RS := isClosed_le fS.contMDiff.continuous continuous_const
  have hiF : Continuous iF :=
    continuous_subtype_val.comp FF.embedding.contMDiff.continuous
  have hiS : Continuous iS := v.embedding.contMDiff.continuous
  have hOpenAnn : IsOpen {p : A | p.2.val ∈ (V : Set ℝ)} :=
    V.isOpen.preimage (continuous_subtype_val.comp continuous_snd)
  have hOpenS : IsOpen {p : ↥RS | 1 - aS - eta < fS p.val} :=
    isOpen_lt continuous_const (fS.contMDiff.continuous.comp continuous_subtype_val)
  have hOpenRange : IsOpen (range (fun p => (⟨G p, hmem p⟩ : ↥K))) :=
    actual_union_isOpen_range RF RS hRFclosed hRSclosed iF F iS
      hiF hFsmooth.continuous hiS G hmem
      (fun p : A => p.2.val ∈ (V : Set ℝ))
      (fun p : ↥RS => 1 - aS - eta < fS p.val)
      hOpenAnn hOpenS hNoF hAnnPre hSPre
  have hGemb : Topology.IsEmbedding G :=
    negative_seam_ambient_isEmbedding _ V rho hVwindow H hHsmooth.continuous hHinj
  refine ⟨hGsmooth, hGinj, hGDinj, hGpos, hGneg, hmem, ?_, hNoF, hAnnPre, hSPre⟩
  exact ⟨hGemb.codRestrict K hmem, hOpenRange⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionNegativeSeam
