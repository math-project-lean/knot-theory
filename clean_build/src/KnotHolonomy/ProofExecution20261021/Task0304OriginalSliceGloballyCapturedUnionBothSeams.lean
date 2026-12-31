import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionNegativeSeam
import KnotHolonomy.ProofExecution20261021.Task0304OriginalSurfacePositiveRoundingHalfChartConnection
import KnotHolonomy.ProofExecution20261021.Task0304OriginalRetainedSurfaceImagesDisjoint
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Order.Compact

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionBothSeams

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
open Task0304OriginalSliceGloballyCapturedUnionNegativeSeam
open Task0304OriginalSurfacePositiveRoundingHalfChartConnection
open Task0304OriginalRetainedSurfaceImagesDisjoint

private theorem positive_seam_ambient_isEmbedding
    (TF VF : TopologicalSpace.Opens ℝ)
    (rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥TF ↥VF ∞)
    (hVF : (VF : Set ℝ) ⊆ Ioo (0 : ℝ) 2)
    (H : Circle × ℝ → E4) (hH : Continuous H) (hHinj : Function.Injective H) :
    _root_.Topology.IsEmbedding
      (fun p : Circle × ↥TF => H (p.1, (rho p.2 : ℝ))) := by
  have hVFcc : (VF : Set ℝ) ⊆ Icc (0 : ℝ) 2 := by
    intro x hx
    exact ⟨(hVF hx).1.le, (hVF hx).2.le⟩
  let intoCompact : ↥TF → ↥(Icc (0 : ℝ) 2) :=
    (Set.inclusion hVFcc) ∘ rho.toHomeomorph
  have hIntoCompact : _root_.Topology.IsEmbedding intoCompact :=
    (_root_.Topology.IsEmbedding.inclusion hVFcc).comp
      rho.toHomeomorph.isEmbedding
  have hProduct : _root_.Topology.IsEmbedding
      (Prod.map (id : Circle → Circle) intoCompact) :=
    _root_.Topology.IsEmbedding.id.prodMap hIntoCompact
  let toAmbient : Circle × ↥(Icc (0 : ℝ) 2) → Circle × ℝ :=
    Prod.map id Subtype.val
  have hToAmbient : _root_.Topology.IsEmbedding toAmbient :=
    _root_.Topology.IsEmbedding.id.prodMap _root_.Topology.IsEmbedding.subtypeVal
  have hRestriction : _root_.Topology.IsEmbedding (H ∘ toAmbient) :=
    ((hH.comp hToAmbient.continuous).isClosedEmbedding
      (hHinj.comp hToAmbient.injective)).isEmbedding
  change _root_.Topology.IsEmbedding
    ((H ∘ toAmbient) ∘ Prod.map (id : Circle → Circle) intoCompact)
  exact hRestriction.comp hProduct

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
  have hquot : _root_.Topology.IsQuotientMap q :=
    _root_.Topology.IsQuotientMap.of_surjective_continuous hqsurj hqcont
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

theorem original_slice_globally_captured_union_both_seams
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
                _root_.Topology.IsEmbedding (fun a : Tδ => J a.val) ∧
                let Aδ : Set (Circle × (ℝ × (IF × IS))) :=
                  {a | |a.2.1| < δ ∧ a.2.2.1.val < δ ∧ a.2.2.2.val < δ}
                IsOpen Aδ ∧
                  (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Aδ) ∧
                  Aδ ⊆ Tδ ∧ _root_.Topology.IsEmbedding (fun a : Aδ => J a.val) ∧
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
                                  _root_.Topology.IsEmbedding F ∧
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
                                   (∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < aS ∧ eta0 < epsS - aS ∧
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
                                                 _root_.Topology.IsOpenEmbedding (fun p : Circle × ↥T => (⟨G p, hmem p⟩ : ↥K)) ∧
                                                 (∀ p : ↥RF, iF p.val ∉ Set.range G) ∧
                                                 (∀ p : A, F p ∈ Set.range G ↔ p.2.val ∈ (V : Set ℝ)) ∧
                                                 (∀ p : ↥RS, iS p.val ∈ Set.range G ↔ 1 - aS - eta < fS p.val)) ∧
                                   (∃ eta0F : ℝ, 0 < eta0F ∧ eta0F < aF ∧ eta0F < epsF - aF ∧
                                      let T0F : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0F) eta0F, isOpen_Ioo⟩
                                      let U0F : TopologicalSpace.Opens SF.core.carrier :=
                                        ⟨{p | |(1 - fF p) - aF| < eta0F},
                                          isOpen_lt (((continuous_const.sub fF.contMDiff.continuous).sub
                                            continuous_const).abs) continuous_const⟩
                                      ∃ DF : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel
                                          (Circle × ↥T0F) ↥U0F ∞,
                                        (∀ p : Circle × ↥T0F,
                                          (DF p).val = curve fF bcF (qF p.1, aF + p.2.val)) ∧
                                        (∀ p : Circle × ↥T0F, fF (DF p).val = 1 - (aF + p.2.val)) ∧
                                        (∀ p : Circle × ↥T0F, fF (DF p).val ≤ 1 - aF ↔ 0 ≤ p.2.val) ∧
                                        ∃ (etaF : ℝ) (hetaF : 0 < etaF) (hetaeta0F : etaF < eta0F),
                                          ∃ VF : TopologicalSpace.Opens ℝ, (1 : ℝ) ∈ VF ∧
                                            (VF : Set ℝ) ⊆ Ioo (0 : ℝ) 2 ∧
                                            let TF : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaF) etaF, isOpen_Ioo⟩
                                            ∃ rhoF : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥TF ↥VF ∞,
                                              (rhoF ⟨0, by constructor <;> linarith⟩ : ℝ) = 1 ∧
                                              (∀ s : ↥TF, (cF (rhoF s)).val = aF + s.val) ∧
                                              (∀ s : ↥TF,
                                                (s.val ≤ 0 ↔ (rhoF s : ℝ) ≤ 1) ∧
                                                (0 ≤ s.val ↔ (1 : ℝ) ≤ (rhoF s : ℝ))) ∧
                                              let liftF : ↥TF → ↥T0F := fun s =>
                                                ⟨s.val, by
                                                  obtain ⟨hslo, hshi⟩ := s.property
                                                  constructor <;> linarith⟩
                                              let GF : Circle × ↥TF → E4 := fun p => H (p.1, (rhoF p.2 : ℝ))
                                              ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ GF ∧
                                                Function.Injective GF ∧
                                                (∀ p : Circle × ↥TF, Function.Injective
                                                  (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) GF p)) ∧
                                                (∀ p : Circle × ↥TF, 0 ≤ p.2.val →
                                                  GF p = iF (DF (p.1, liftF p.2)).val) ∧
                                                (∀ p : Circle × ↥TF, p.2.val ≤ 0 →
                                                  ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rhoF p.2 : ℝ) ∧
                                                    GF p = F (p.1, r)) ∧
                                                ∃ hmemF : ∀ p : Circle × ↥TF, GF p ∈ K,
                                                  _root_.Topology.IsOpenEmbedding
                                                    (fun p : Circle × ↥TF => (⟨GF p, hmemF p⟩ : ↥K)) ∧
                                                  (∀ p : ↥RS, iS p.val ∉ Set.range GF) ∧
                                                  (∀ p : A, F p ∈ Set.range GF ↔ p.2.val ∈ (VF : Set ℝ)) ∧
                                                  (∀ p : ↥RF, iF p.val ∈ Set.range GF ↔ 1 - aF - etaF < fF p.val)))
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, halign, B, hcols, hBsmooth, hrest⟩ :=
    original_slice_globally_captured_union_negative_seam m hm h2 w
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
    hposS, hposF, hinterS, hinterF, hNegative⟩ := hAnnrest
  refine ⟨hAcompact, hFsmooth, hFembed, hFDinj, hminus, hplus,
    hposS, hposF, hinterS, hinterF, ?_⟩
  intro aS aF RF RS iF iS K
  refine ⟨hNegative, ?_⟩
  have haFlt : aF < epsF := by
    change (cF 1).val < epsF
    rw [hcF 1]
    exact lt_trans (hcBounds 1).2.1 hτF
  obtain ⟨eta0F, heta0F, heta0aF, heta0epsF, hDrestF⟩ :=
    original_surface_positive_rounding_halfchart_connection SF iF epsS hS
      c hcSmooth hcSecondZero (hcFirstDerivPos 1 (by norm_num))
      cF cS hcF hcS J hfaceF hHsmooth hHinj hHDinj hposF haFlt
  refine ⟨eta0F, heta0F, heta0aF, heta0epsF, ?_⟩
  intro T0F U0F
  obtain ⟨DF, hDF, hDFvalue, hDFretained,
    etaF, hetaF, hetaeta0F, VF, honeVF, hVFwindow, hRhoRestF⟩ := hDrestF
  refine ⟨DF, hDF, hDFvalue, hDFretained,
    etaF, hetaF, hetaeta0F, VF, honeVF, hVFwindow, ?_⟩
  intro TF
  obtain ⟨rhoF, hRhoZeroF, hRhoRightF, hRhoOrderF, hGFrest⟩ := hRhoRestF
  refine ⟨rhoF, hRhoZeroF, hRhoRightF, hRhoOrderF, ?_⟩
  intro liftF GF
  obtain ⟨hGFsmooth, hGFinj, hGFDinj, hGFpos, hGFneg⟩ := hGFrest
  refine ⟨hGFsmooth, hGFinj, hGFDinj, hGFpos, hGFneg, ?_⟩
  have hSall := hinterS
  have hFall := hinterF
  have hdisjoint : Disjoint (iF '' RF) (iS '' RS) :=
    original_retained_surface_images_disjoint
      SF w.surface _ Kprime FF v aF aS hposF hposS
  have hFinj : Function.Injective iF := by
    intro x y hxy
    apply FF.embedding.isEmbedding.injective
    exact Subtype.ext hxy
  have hmemF : ∀ p : Circle × ↥TF, GF p ∈ K := by
    intro p
    change GF p ∈ (iF '' RF ∪ Set.range F) ∪ iS '' RS
    rcases le_total (0 : ℝ) p.2.val with hp | hp
    · have hret : (DF (p.1, liftF p.2)).val ∈ RF := by
        change fF (DF (p.1, liftF p.2)).val ≤ 1 - aF
        exact (hDFretained (p.1, liftF p.2)).mpr hp
      exact Or.inl (Or.inl
        ⟨(DF (p.1, liftF p.2)).val, hret, (hGFpos p hp).symm⟩)
    · obtain ⟨r, _hr, hpr⟩ := hGFneg p hp
      exact Or.inl (Or.inr ⟨(p.1, r), hpr.symm⟩)

  have hNoS : ∀ p : ↥RS, iS p.val ∉ Set.range GF := by
    intro p hp
    obtain ⟨q, hq⟩ := hp
    by_cases hs : 0 ≤ q.2.val
    · have hret : (DF (q.1, liftF q.2)).val ∈ RF := by
        change fF (DF (q.1, liftF q.2)).val ≤ 1 - aF
        exact (hDFretained (q.1, liftF q.2)).mpr hs
      have hmemRF : iS p.val ∈ iF '' RF :=
        ⟨(DF (q.1, liftF q.2)).val, hret, (hGFpos q hs).symm.trans hq⟩
      have hmemRS : iS p.val ∈ iS '' RS := ⟨p.val, p.property, rfl⟩
      exact Set.disjoint_left.mp hdisjoint hmemRF hmemRS
    · have hs' : q.2.val ≤ 0 := by linarith
      obtain ⟨r, hr, hqr⟩ := hGFneg q hs'
      have hrminus : r.val = -1 :=
        ((hSall q.1 r p.val).mp (hqr.symm.trans hq)).1
      have hrpos : 0 < (rhoF q.2 : ℝ) :=
        (hVFwindow (rhoF q.2).property).1
      linarith

  have hAnnPreF : ∀ p : A,
      F p ∈ Set.range GF ↔ p.2.val ∈ (VF : Set ℝ) := by
    intro p
    constructor
    · rintro ⟨q, hq⟩
      have hHq : H (q.1, (rhoF q.2 : ℝ)) = H (p.1, p.2.val) := hq
      have hcoord : (rhoF q.2 : ℝ) = p.2.val :=
        congrArg (fun x : Circle × ℝ => x.2) (hHinj hHq)
      exact hcoord ▸ (rhoF q.2).property
    · intro hp
      let s : ↥TF := rhoF.symm ⟨p.2.val, hp⟩
      refine ⟨(p.1, s), ?_⟩
      change H (p.1, (rhoF s : ℝ)) = H (p.1, p.2.val)
      have hrho : (rhoF s : ℝ) = p.2.val :=
        congrArg Subtype.val (rhoF.apply_symm_apply ⟨p.2.val, hp⟩)
      rw [hrho]

  have hFPreF : ∀ p : ↥RF,
      iF p.val ∈ Set.range GF ↔ 1 - aF - etaF < fF p.val := by
    intro p
    constructor
    · rintro ⟨q, hq⟩
      have hnonneg : 0 ≤ q.2.val := by
        rcases le_total (0 : ℝ) q.2.val with hs | hs
        · exact hs
        · obtain ⟨r, hr, hqr⟩ := hGFneg q hs
          have hrone : r.val = 1 :=
            ((hFall q.1 r p.val).mp (hqr.symm.trans hq)).1
          apply (hRhoOrderF q.2).2.mpr
          linarith
      have hpoint : (DF (q.1, liftF q.2)).val = p.val :=
        hFinj ((hGFpos q hnonneg).symm.trans hq)
      have hvalue := hDFvalue (q.1, liftF q.2)
      change fF (DF (q.1, liftF q.2)).val =
        1 - (aF + q.2.val) at hvalue
      rw [hpoint] at hvalue
      have hsmall : q.2.val < etaF := q.2.property.2
      linarith
    · intro hp
      have hret : fF p.val ≤ 1 - aF := p.property
      have hnonneg : 0 ≤ (1 - fF p.val) - aF := by linarith
      have hsmall : (1 - fF p.val) - aF < etaF := by linarith
      let s : ↥TF := ⟨(1 - fF p.val) - aF, by
        constructor
        · linarith [hetaF]
        · exact hsmall⟩
      let p0 : ↥{x : SF.core.carrier | |(1 - fF x) - aF| < eta0F} :=
        ⟨p.val, by
          change |(1 - fF p.val) - aF| < eta0F
          rw [abs_of_nonneg hnonneg]
          linarith [hetaeta0F]⟩
      let q := DF.symm p0
      have hDq : (DF q).val = p.val :=
        congrArg Subtype.val (DF.apply_symm_apply p0)
      have hqvalue := hDFvalue q
      rw [hDq] at hqvalue
      have hpoint : (q.1, liftF s) = q := by
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (1 - fF p.val) - aF = q.2.val
          linarith
      refine ⟨(q.1, s), ?_⟩
      calc
        GF (q.1, s) = iF (DF (q.1, liftF s)).val :=
          hGFpos (q.1, s) hnonneg
        _ = iF (DF q).val :=
          congrArg (fun x => iF (DF x).val) hpoint
        _ = iF p.val := congrArg iF hDq
  have hRFclosed : IsClosed RF :=
    isClosed_le fF.contMDiff.continuous continuous_const
  have hRSclosed : IsClosed RS :=
    isClosed_le fS.contMDiff.continuous continuous_const
  have hiF : Continuous iF :=
    continuous_subtype_val.comp FF.embedding.contMDiff.continuous
  have hiS : Continuous iS := v.embedding.contMDiff.continuous
  have hAnnOpen : IsOpen {p : A | p.2.val ∈ (VF : Set ℝ)} :=
    VF.isOpen.preimage (continuous_subtype_val.comp continuous_snd)
  have hFOpen : IsOpen {p : ↥RF | 1 - aF - etaF < fF p.val} :=
    isOpen_lt continuous_const (fF.contMDiff.continuous.comp continuous_subtype_val)
  have hUnionSwap : (iS '' RS ∪ Set.range F) ∪ iF '' RF = K := by
    change (iS '' RS ∪ Set.range F) ∪ iF '' RF =
      (iF '' RF ∪ Set.range F) ∪ iS '' RS
    ext z
    simp only [Set.mem_union]
    tauto
  have hmemSwap : ∀ p : Circle × ↥TF,
      GF p ∈ (iS '' RS ∪ Set.range F) ∪ iF '' RF := by
    intro p
    rw [hUnionSwap]
    exact hmemF p
  have hOpenSwap : IsOpen (Set.range (fun p : Circle × ↥TF =>
      (⟨GF p, hmemSwap p⟩ : ↥((iS '' RS ∪ Set.range F) ∪ iF '' RF)))) :=
    actual_union_isOpen_range RS RF hRSclosed hRFclosed
      iS F iF hiS hFsmooth.continuous hiF GF hmemSwap
      (fun p : A => p.2.val ∈ (VF : Set ℝ))
      (fun p : ↥RF => 1 - aF - etaF < fF p.val)
      hAnnOpen hFOpen hNoS hAnnPreF hFPreF
  have hOpenK : IsOpen (Set.range (fun p : Circle × ↥TF =>
      (⟨GF p, hmemF p⟩ : ↥K))) := by
    let eK : ↥((iS '' RS ∪ Set.range F) ∪ iF '' RF) ≃ₜ ↥K :=
      Homeomorph.setCongr hUnionSwap
    have hPoint (p : Circle × ↥TF) :
        eK (⟨GF p, hmemSwap p⟩ : ↥((iS '' RS ∪ Set.range F) ∪ iF '' RF)) =
          (⟨GF p, hmemF p⟩ : ↥K) := by
      apply Subtype.ext
      rfl
    have hImage :
        eK '' Set.range (fun p : Circle × ↥TF =>
          (⟨GF p, hmemSwap p⟩ : ↥((iS '' RS ∪ Set.range F) ∪ iF '' RF))) =
        Set.range (fun p : Circle × ↥TF => (⟨GF p, hmemF p⟩ : ↥K)) := by
      ext y
      constructor
      · rintro ⟨x, ⟨p, hp⟩, hxy⟩
        refine ⟨p, ?_⟩
        exact (hPoint p).symm.trans ((congrArg eK hp).trans hxy)
      · rintro ⟨p, rfl⟩
        exact ⟨⟨GF p, hmemSwap p⟩, ⟨p, rfl⟩, hPoint p⟩
    rw [← hImage]
    exact eK.isOpenMap _ hOpenSwap
  have hAmbient : _root_.Topology.IsEmbedding GF :=
    positive_seam_ambient_isEmbedding TF VF rhoF hVFwindow H
      hHsmooth.continuous hHinj
  have hCore : _root_.Topology.IsEmbedding
      (fun p : Circle × ↥TF => (⟨GF p, hmemF p⟩ : ↥K)) := by
    change _root_.Topology.IsEmbedding (Set.codRestrict GF K hmemF)
    exact hAmbient.codRestrict K hmemF
  exact ⟨hmemF, ⟨hCore, hOpenK⟩, hNoS, hAnnPreF, hFPreF⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionBothSeams
