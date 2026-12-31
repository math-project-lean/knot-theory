import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionBothSeams
import Mathlib.Topology.Maps.Basic

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u
namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover
open Set Function _root_.Topology Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSliceGloballyCapturedUnionBothSeams
open Task0304OriginalRetainedSurfaceImagesDisjoint

private theorem corestrict_open_of_range_diff
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (K C : Set Z) (j : X → Z) (hj : _root_.Topology.IsEmbedding j)
    (hm : ∀ x, j x ∈ K) (hC : IsClosed C) (hrange : range j = K \ C) :
    _root_.Topology.IsOpenEmbedding (fun x => (⟨j x, hm x⟩ : ↥K)) := by
  let k : X → ↥K := fun x => ⟨j x, hm x⟩
  have hk : Continuous k := hj.continuous.subtype_mk hm
  have hkEmb : _root_.Topology.IsEmbedding k := by
    refine _root_.Topology.IsEmbedding.of_comp hk
      (continuous_subtype_val : Continuous (Subtype.val : ↥K → Z)) ?_
    change _root_.Topology.IsEmbedding j
    exact hj
  have hrangeK : range k = (Subtype.val : ↥K → Z) ⁻¹' Cᶜ := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      change j x ∉ C
      have hx : j x ∈ K \ C := by
        rw [← hrange]
        exact ⟨x, rfl⟩
      exact hx.2
    · intro hz
      change (z : Z) ∉ C at hz
      have hzj : (z : Z) ∈ range j := by
        rw [hrange]
        exact ⟨z.property, hz⟩
      obtain ⟨x, hx⟩ := hzj
      exact ⟨x, Subtype.ext hx⟩
  change _root_.Topology.IsOpenEmbedding k
  refine ⟨hkEmb, ?_⟩
  rw [hrangeK]
  exact hC.isOpen_compl.preimage continuous_subtype_val

/-- A cut point uses the supplied D inverse and both supplied halves at time zero. -/
private theorem same_cut_inverse_capture
    {X Z : Type*} (f : X → ℝ) (a eta0 eta : ℝ)
    (heta0 : 0 < eta0) (heta : 0 < eta)
    (D : (Circle × ↥(Ioo (-eta0) eta0)) ≃
      {x : X // |(1 - f x) - a| < eta0})
    (hvalue : ∀ q, f (D q).val = 1 - (a + q.2.val))
    (lift : ↥(Ioo (-eta) eta) → ↥(Ioo (-eta0) eta0))
    (hlift : ∀ s, (lift s).val = s.val)
    (i : X → Z) (G : Circle × ↥(Ioo (-eta) eta) → Z)
    (F : Circle × ↥(Icc (-1 : ℝ) 1) → Z)
    (hret : ∀ p : Circle × ↥(Ioo (-eta) eta), 0 ≤ p.2.val → G p = i (D (p.1, lift p.2)).val)
    (hann : ∀ p : Circle × ↥(Ioo (-eta) eta), p.2.val ≤ 0 → ∃ r, G p = F (p.1, r)) :
    ∀ x, f x = 1 - a → i x ∈ range G ∧ i x ∈ range F := by
  intro x hx
  have hxU : |(1 - f x) - a| < eta0 := by
    have hz : (1 - f x) - a = 0 := by linarith
    simpa only [hz, abs_zero] using heta0
  let v := (⟨x, hxU⟩ : {x : X // |(1 - f x) - a| < eta0})
  let q := D.symm v
  have hDqx : (D q).val = x := congrArg Subtype.val (D.apply_symm_apply v)
  have ht : q.2.val = 0 := by
    have hv := hvalue q
    rw [hDqx, hx] at hv
    linarith
  let s0 : ↥(Ioo (-eta) eta) := ⟨0, by constructor <;> linarith⟩
  have hliftzero : lift s0 = q.2 := by
    apply Subtype.ext
    calc
      (lift s0).val = s0.val := hlift s0
      _ = 0 := rfl
      _ = q.2.val := ht.symm
  have hpair : (q.1, lift s0) = q := by
    apply Prod.ext
    · rfl
    · exact hliftzero
  have hG : G (q.1, s0) = i x := by
    calc
      G (q.1, s0) = i (D (q.1, lift s0)).val := hret _ le_rfl
      _ = i (D q).val := by rw [hpair]
      _ = i x := congrArg i hDqx
  obtain ⟨r, hr⟩ := hann (q.1, s0) le_rfl
  exact ⟨⟨(q.1, s0), hG⟩, ⟨(q.1, r), hr.symm.trans hG⟩⟩

private theorem literal_interior_cover
    {X Y P Q : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (fx : X → ℝ) (fy : Y → ℝ) (cx cy : ℝ)
    (i : X → E4) (j : Y → E4)
    (F : Circle × ↥(Icc (-1 : ℝ) 1) → E4) (GS : Q → E4) (GF : P → E4)
    (hi : _root_.Topology.IsEmbedding i) (hj : _root_.Topology.IsEmbedding j)
    (hF : _root_.Topology.IsEmbedding F)
    (hci : IsClosed (i '' {x | fx x ≤ cx}))
    (hcj : IsClosed (j '' {y | fy y ≤ cy})) (hcF : IsClosed (range F))
    (hdis : Disjoint (i '' {x | fx x ≤ cx}) (j '' {y | fy y ≤ cy}))
    (hFx : ∀ p x, F p = i x → p.2.val = 1 ∧ fx x = cx)
    (hFy : ∀ p y, F p = j y → p.2.val = -1 ∧ fy y = cy)
    (cutF : ∀ x, fx x = cx → i x ∈ range GF ∧ i x ∈ range F)
    (cutS : ∀ y, fy y = cy → j y ∈ range GS ∧ j y ∈ range F)
    (endF : ∀ p : Circle × ↥(Icc (-1 : ℝ) 1), p.2.val = 1 → F p ∈ range GF ∧ F p ∈ i '' {x | fx x ≤ cx})
    (endS : ∀ p : Circle × ↥(Icc (-1 : ℝ) 1), p.2.val = -1 → F p ∈ range GS ∧ F p ∈ j '' {y | fy y ≤ cy})
    (hmemS : ∀ p, GS p ∈ (i '' {x | fx x ≤ cx} ∪ range F) ∪ j '' {y | fy y ≤ cy})
    (hmemF : ∀ p, GF p ∈ (i '' {x | fx x ≤ cx} ∪ range F) ∪ j '' {y | fy y ≤ cy}) :
    let RF := {x | fx x ≤ cx}
    let RS := {y | fy y ≤ cy}
    let K := (i '' RF ∪ range F) ∪ j '' RS
    let FI := {x | fx x < cx}
    let SI := {y | fy y < cy}
    let AI := {p : Circle × ↥(Icc (-1 : ℝ) 1) | -1 < p.2.val ∧ p.2.val < 1}
    let jS : Q → ↥K := fun p => ⟨GS p, hmemS p⟩
    let jF : P → ↥K := fun p => ⟨GF p, hmemF p⟩
    ∃ hFI : ∀ p : ↥FI, i p.val ∈ K,
    ∃ hSI : ∀ p : ↥SI, j p.val ∈ K,
    ∃ hAI : ∀ p : ↥AI, F p.val ∈ K,
    let jFI : ↥FI → ↥K := fun p => ⟨i p.val, hFI p⟩
    let jSI : ↥SI → ↥K := fun p => ⟨j p.val, hSI p⟩
    let jAI : ↥AI → ↥K := fun p => ⟨F p.val, hAI p⟩
    _root_.Topology.IsOpenEmbedding jFI ∧ _root_.Topology.IsOpenEmbedding jSI ∧
    _root_.Topology.IsOpenEmbedding jAI ∧
    ((range jS ∪ range jF) ∪ ((range jFI ∪ range jSI) ∪ range jAI)) = univ := by
  classical
  intro RF RS K FI SI AI jS jF
  have hFIrange : range (fun x : ↥FI => i x.val) = K \ (range F ∪ j '' RS) := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      have hx : i x.val ∈ i '' RF := ⟨x.val, (show fx x.val < cx from x.property).le, rfl⟩
      refine ⟨Or.inl (Or.inl hx), ?_⟩
      rintro (⟨p, hp⟩ | hy)
      · exact (ne_of_lt x.property) ((hFx p x.val hp).2)
      · exact (Set.disjoint_left.mp hdis) hx hy
    · rintro ⟨hzK, hzN⟩
      have hnF : z ∉ range F := fun h => hzN (Or.inl h)
      have hnS : z ∉ j '' RS := fun h => hzN (Or.inr h)
      have hx : z ∈ i '' RF := by
        rcases hzK with (hx | hf) | hy
        · exact hx
        · exact False.elim (hnF hf)
        · exact False.elim (hnS hy)
      obtain ⟨x, hx, rfl⟩ := hx
      have hlt : fx x < cx := by
        rcases lt_or_eq_of_le (show fx x ≤ cx from hx) with hlt | heq
        · exact hlt
        · exact False.elim (hnF ((cutF x heq).2))
      exact ⟨⟨x, hlt⟩, rfl⟩
  have hSIrange : range (fun y : ↥SI => j y.val) = K \ (i '' RF ∪ range F) := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      have hy : j y.val ∈ j '' RS := ⟨y.val, (show fy y.val < cy from y.property).le, rfl⟩
      refine ⟨Or.inr hy, ?_⟩
      rintro (hx | ⟨p, hp⟩)
      · exact (Set.disjoint_left.mp hdis) hx hy
      · exact (ne_of_lt y.property) ((hFy p y.val hp).2)
    · rintro ⟨hzK, hzN⟩
      have hnI : z ∉ i '' RF := fun h => hzN (Or.inl h)
      have hnF : z ∉ range F := fun h => hzN (Or.inr h)
      have hy : z ∈ j '' RS := by
        rcases hzK with (hx | hf) | hy
        · exact False.elim (hnI hx)
        · exact False.elim (hnF hf)
        · exact hy
      obtain ⟨y, hy, rfl⟩ := hy
      have hlt : fy y < cy := by
        rcases lt_or_eq_of_le (show fy y ≤ cy from hy) with hlt | heq
        · exact hlt
        · exact False.elim (hnF ((cutS y heq).2))
      exact ⟨⟨y, hlt⟩, rfl⟩
  have hAIrange : range (fun p : ↥AI => F p.val) = K \ (i '' RF ∪ j '' RS) := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      refine ⟨Or.inl (Or.inr ⟨p.val, rfl⟩), ?_⟩
      rintro (⟨x, hx, hxi⟩ | ⟨y, hy, hyj⟩)
      · exact (ne_of_lt p.property.2) ((hFx p.val x hxi.symm).1)
      · exact (ne_of_lt p.property.1) ((hFy p.val y hyj.symm).1).symm
    · rintro ⟨hzK, hzN⟩
      have hnI : z ∉ i '' RF := fun h => hzN (Or.inl h)
      have hnJ : z ∉ j '' RS := fun h => hzN (Or.inr h)
      have hf : z ∈ range F := by
        rcases hzK with (hx | hf) | hy
        · exact False.elim (hnI hx)
        · exact hf
        · exact False.elim (hnJ hy)
      obtain ⟨p, rfl⟩ := hf
      have hlo : -1 < p.2.val := by
        rcases lt_or_eq_of_le p.2.property.1 with hlt | heq
        · exact hlt
        · exact False.elim (hnJ ((endS p heq.symm).2))
      have hhi : p.2.val < 1 := by
        rcases lt_or_eq_of_le p.2.property.2 with hlt | heq
        · exact hlt
        · exact False.elim (hnI ((endF p heq).2))
      exact ⟨⟨p, ⟨hlo, hhi⟩⟩, rfl⟩
  have hcover : K ⊆ ((((range GS ∪ range GF) ∪
      range (fun x : ↥FI => i x.val)) ∪ range (fun y : ↥SI => j y.val)) ∪
      range (fun p : ↥AI => F p.val)) := by
    intro z hz
    rcases hz with (hx | hf) | hy
    · obtain ⟨x, hx, rfl⟩ := hx
      rcases lt_or_eq_of_le (show fx x ≤ cx from hx) with hlt | heq
      · exact Or.inl (Or.inl (Or.inr ⟨⟨x, hlt⟩, rfl⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ((cutF x heq).1))))
    · obtain ⟨p, rfl⟩ := hf
      rcases lt_or_eq_of_le p.2.property.1 with hlo | heq
      · rcases lt_or_eq_of_le p.2.property.2 with hhi | heq
        · exact Or.inr ⟨⟨p, ⟨hlo, hhi⟩⟩, rfl⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inr ((endF p heq).1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ((endS p heq.symm).1))))
    · obtain ⟨y, hy, rfl⟩ := hy
      rcases lt_or_eq_of_le (show fy y ≤ cy from hy) with hlt | heq
      · exact Or.inl (Or.inr ⟨⟨y, hlt⟩, rfl⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl ((cutS y heq).1))))
  have hFI : ∀ p : ↥FI, i p.val ∈ K := fun p =>
    Or.inl (Or.inl ⟨p.val, (show fx p.val < cx from p.property).le, rfl⟩)
  have hSI : ∀ p : ↥SI, j p.val ∈ K := fun p =>
    Or.inr ⟨p.val, (show fy p.val < cy from p.property).le, rfl⟩
  have hAI : ∀ p : ↥AI, F p.val ∈ K := fun p => Or.inl (Or.inr ⟨p.val, rfl⟩)
  refine ⟨hFI, hSI, hAI, ?_⟩
  intro jFI jSI jAI
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact corestrict_open_of_range_diff K (range F ∪ j '' RS) _
      (hi.comp _root_.Topology.IsEmbedding.subtypeVal) hFI (hcF.union hcj) hFIrange
  · exact corestrict_open_of_range_diff K (i '' RF ∪ range F) _
      (hj.comp _root_.Topology.IsEmbedding.subtypeVal) hSI (hci.union hcF) hSIrange
  · exact corestrict_open_of_range_diff K (i '' RF ∪ j '' RS) _
      (hF.comp _root_.Topology.IsEmbedding.subtypeVal) hAI (hci.union hcj) hAIrange
  · ext p
    constructor
    · intro _
      trivial
    · intro _
      rcases hcover p.property with (((hs | hf) | hfi) | hsi) | hai
      · obtain ⟨q, hq⟩ := hs
        exact Or.inl (Or.inl ⟨q, Subtype.ext hq⟩)
      · obtain ⟨q, hq⟩ := hf
        exact Or.inl (Or.inr ⟨q, Subtype.ext hq⟩)
      · obtain ⟨q, hq⟩ := hfi
        exact Or.inr (Or.inl (Or.inl ⟨q, Subtype.ext hq⟩))
      · obtain ⟨q, hq⟩ := hsi
        exact Or.inr (Or.inl (Or.inr ⟨q, Subtype.ext hq⟩))
      · obtain ⟨q, hq⟩ := hai
        exact Or.inr (Or.inr ⟨q, Subtype.ext hq⟩)

theorem original_slice_literal_union_interior_open_cover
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
                                                 _root_.Topology.IsOpenEmbedding (fun p : Circle × ↥T => (⟨G p, hmem p⟩ : ↥K)) ∧
                                                 (∀ p : ↥RF, iF p.val ∉ Set.range G) ∧
                                                 (∀ p : A, F p ∈ Set.range G ↔ p.2.val ∈ (V : Set ℝ)) ∧
                                                 (∀ p : ↥RS, iS p.val ∈ Set.range G ↔ 1 - aS - eta < fS p.val) ∧
                                   ∃ eta0F : ℝ, 0 < eta0F ∧ eta0F < aF ∧ eta0F < epsF - aF ∧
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
                                                  (∀ p : ↥RF, iF p.val ∈ Set.range GF ↔ 1 - aF - etaF < fF p.val) ∧
                                                  let FI : Set SF.core.carrier := {p | fF p < 1 - aF}
                                                  let SI : Set w.surface.core.carrier := {p | fS p < 1 - aS}
                                                  let AI : Set A := {p | -1 < p.2.val ∧ p.2.val < 1}
                                                  let jS : Circle × ↥T → ↥K := fun p => ⟨G p, hmem p⟩
                                                  let jF : Circle × ↥TF → ↥K := fun p => ⟨GF p, hmemF p⟩
                                                  ∃ hFI : ∀ p : ↥FI, iF p.val ∈ K,
                                                  ∃ hSI : ∀ p : ↥SI, iS p.val ∈ K,
                                                  ∃ hAI : ∀ p : ↥AI, F p.val ∈ K,
                                                  let jFI : ↥FI → ↥K := fun p => ⟨iF p.val, hFI p⟩
                                                  let jSI : ↥SI → ↥K := fun p => ⟨iS p.val, hSI p⟩
                                                  let jAI : ↥AI → ↥K := fun p => ⟨F p.val, hAI p⟩
                                                  _root_.Topology.IsOpenEmbedding jFI ∧
                                                  _root_.Topology.IsOpenEmbedding jSI ∧
                                                  _root_.Topology.IsOpenEmbedding jAI ∧
                                                  ((Set.range jS ∪ Set.range jF) ∪
                                                    ((Set.range jFI ∪ Set.range jSI) ∪ Set.range jAI)) = Set.univ)
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, halign, B, hcols, hBsmooth, hrest⟩ :=
    original_slice_globally_captured_union_both_seams m hm h2 w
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
    hposS, hposF, hinterS, hinterF, hBoth⟩ := hAnnrest
  refine ⟨hAcompact, hFsmooth, hFembed, hFDinj, hminus, hplus,
    hposS, hposF, hinterS, hinterF, ?_⟩
  intro aS aF RF RS iF iS K
  obtain ⟨hNegative, hPositive⟩ := hBoth
  obtain ⟨eta0, heta0, heta0a, heta0eps, hNegD⟩ := hNegative
  refine ⟨eta0, heta0, heta0a, heta0eps, ?_⟩
  intro T0 U0
  obtain ⟨D, hDcurve, hDvalue, hDret, eta, heta, hetaeta0,
    V, hVminus, hVsubset, hNegRho⟩ := hNegD
  refine ⟨D, hDcurve, hDvalue, hDret, eta, heta, hetaeta0,
    V, hVminus, hVsubset, ?_⟩
  intro T
  obtain ⟨rho, hrho0, hrhovalue, hrhoorder, hNegG⟩ := hNegRho
  refine ⟨rho, hrho0, hrhovalue, hrhoorder, ?_⟩
  intro lift G
  obtain ⟨hGsmooth, hGinj, hGDinj, hGret, hGAnn, hmem, hGopen,
    hGmissF, hGpreA, hGpreS⟩ := hNegG
  refine ⟨hGsmooth, hGinj, hGDinj, hGret, hGAnn, hmem, hGopen,
    hGmissF, hGpreA, hGpreS, ?_⟩
  obtain ⟨eta0F, heta0F, heta0Fa, heta0Feps, hPosD⟩ := hPositive
  refine ⟨eta0F, heta0F, heta0Fa, heta0Feps, ?_⟩
  intro T0F U0F
  obtain ⟨DF, hDFcurve, hDFvalue, hDFret, etaF, hetaF, hetaFeta0F,
    VF, hVFplus, hVFsubset, hPosRho⟩ := hPosD
  refine ⟨DF, hDFcurve, hDFvalue, hDFret, etaF, hetaF, hetaFeta0F,
    VF, hVFplus, hVFsubset, ?_⟩
  intro TF
  obtain ⟨rhoF, hrhoF0, hrhoFvalue, hrhoForder, hPosG⟩ := hPosRho
  refine ⟨rhoF, hrhoF0, hrhoFvalue, hrhoForder, ?_⟩
  intro liftF GF
  obtain ⟨hGFsmooth, hGFinj, hGFDinj, hGFret, hGFAnn, hmemF, hGFopen,
    hGFmissS, hGFpreA, hGFpreF⟩ := hPosG
  refine ⟨hGFsmooth, hGFinj, hGFDinj, hGFret, hGFAnn, hmemF, hGFopen,
    hGFmissS, hGFpreA, hGFpreF, ?_⟩
  have hiF : _root_.Topology.IsEmbedding iF :=
    _root_.Topology.IsEmbedding.subtypeVal.comp FF.embedding.isEmbedding
  have hiS : _root_.Topology.IsEmbedding iS := v.embedding.isEmbedding
  have hRFclosed : IsClosed RF := isClosed_le fF.contMDiff.continuous continuous_const
  have hRSclosed : IsClosed RS := isClosed_le fS.contMDiff.continuous continuous_const
  have hRFimage : IsClosed (iF '' RF) :=
    (hRFclosed.isCompact.image hiF.continuous).isClosed
  have hRSimage : IsClosed (iS '' RS) :=
    (hRSclosed.isCompact.image hiS.continuous).isClosed
  have hFrange : IsClosed (range F) := by
    have hc := hAcompact.image hFembed.continuous
    simpa only [Set.image_univ] using hc.isClosed
  have hdis : Disjoint (iF '' RF) (iS '' RS) :=
    original_retained_surface_images_disjoint SF w.surface _ Kprime FF v
      aF aS hposF hposS
  let t0 : ↥T0 := ⟨0, by constructor <;> linarith⟩
  let t0F : ↥T0F := ⟨0, by constructor <;> linarith⟩
  have hcurveS (z : Circle) : fS (curve fS bcS (qS z, aS)) = 1 - aS := by
    have hv := hDvalue (z, t0)
    rw [hDcurve] at hv
    simpa only [t0, add_zero] using hv
  have hcurveF (z : Circle) : fF (curve fF bcF (qF z, aF)) = 1 - aF := by
    have hv := hDFvalue (z, t0F)
    rw [hDFcurve] at hv
    simpa only [t0F, add_zero] using hv
  have hAnnF : ∀ p : A, ∀ x : SF.core.carrier,
      F p = iF x → p.2.val = 1 ∧ fF x = 1 - aF := by
    intro p x hx
    obtain ⟨hr, hp⟩ := (hinterF p.1 p.2 x).mp hx
    refine ⟨hr, ?_⟩
    rw [hp]
    exact hcurveF p.1
  have hAnnS : ∀ p : A, ∀ x : w.surface.core.carrier,
      F p = iS x → p.2.val = -1 ∧ fS x = 1 - aS := by
    intro p x hx
    obtain ⟨hr, hp⟩ := (hinterS p.1 p.2 x).mp hx
    refine ⟨hr, ?_⟩
    rw [hp]
    exact hcurveS p.1
  have hcutF : ∀ x : SF.core.carrier, fF x = 1 - aF →
      iF x ∈ range GF ∧ iF x ∈ range F :=
    same_cut_inverse_capture fF aF eta0F etaF heta0F hetaF
      DF.toHomeomorph.toEquiv hDFvalue liftF (fun _ => rfl) iF GF F hGFret
      (fun p hp => by
        obtain ⟨r, hr, heq⟩ := hGFAnn p hp
        exact ⟨r, heq⟩)
  have hcutS : ∀ x : w.surface.core.carrier, fS x = 1 - aS →
      iS x ∈ range G ∧ iS x ∈ range F :=
    same_cut_inverse_capture fS aS eta0 eta heta0 heta
      D.toHomeomorph.toEquiv hDvalue lift (fun _ => rfl) iS G F hGret
      (fun p hp => by
        obtain ⟨r, hr, heq⟩ := hGAnn p hp
        exact ⟨r, heq⟩)
  have hendF : ∀ p : A, p.2.val = 1 →
      F p ∈ range GF ∧ F p ∈ iF '' RF := by
    intro p hp
    have hV : p.2.val ∈ (VF : Set ℝ) := by rw [hp]; exact hVFplus
    refine ⟨(hGFpreA p).mpr hV, ?_⟩
    let x := curve fF bcF (qF p.1, aF)
    have heq : F p = iF x := (hinterF p.1 p.2 x).mpr ⟨hp, rfl⟩
    refine ⟨x, ?_, heq.symm⟩
    exact (hcurveF p.1).le
  have hendS : ∀ p : A, p.2.val = -1 →
      F p ∈ range G ∧ F p ∈ iS '' RS := by
    intro p hp
    have hV : p.2.val ∈ (V : Set ℝ) := by rw [hp]; exact hVminus
    refine ⟨(hGpreA p).mpr hV, ?_⟩
    let x := curve fS bcS (qS p.1, aS)
    have heq : F p = iS x := (hinterS p.1 p.2 x).mpr ⟨hp, rfl⟩
    refine ⟨x, ?_, heq.symm⟩
    exact (hcurveS p.1).le
  exact literal_interior_cover fF fS (1 - aF) (1 - aS) iF iS F G GF
    hiF hiS hFembed hRFimage hRSimage hFrange hdis hAnnF hAnnS
    hcutF hcutS hendF hendS hmem hmemF

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceLiteralUnionInteriorCover
