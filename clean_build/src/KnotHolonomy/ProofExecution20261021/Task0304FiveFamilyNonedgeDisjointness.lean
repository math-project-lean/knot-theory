import KnotHolonomy.ProofExecution20261021.Task0304CapOpenEmbeddingApplication

noncomputable section
open scoped Manifold ContDiff _root_.Topology
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304FiveFamilyNonedgeDisjointness

open Set Function
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofExecution20261021.Task0304PhysicalCompactSeifertBundle

set_option autoImplicit false

/-- The six nonedges of the original five physical families, on the same literal
`ULift.u K`. The two seams retain their given clocks and their common H. -/
theorem actual_five_family_nonedge_disjointness
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m))
    (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
    (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle) :
    let SF := physicalPositiveSurface m hm
    let FF := physicalPositiveSeifertSurface m hm
    let fF := initialRelativeFunction (S := SF.core.carrier)
    let fS := initialRelativeFunction (S := w.surface.core.carrier)
    let bcF := core_boundary_conditions SF.core
    let bcS := core_boundary_conditions w.surface.core
    let epsF := collarWidth fF bcF
    let epsS := collarWidth fS bcS
    let qF : Circle → Boundary (S := SF.core.carrier) := fun z =>
      ⟨SF.boundary.map z, by
        rw [← SF.boundary.wholeBoundary]
        exact ⟨z,rfl⟩⟩
    let qS : Circle → Boundary (S := w.surface.core.carrier) := fun z =>
      ⟨w.surface.boundary.map (e z), by
        rw [← w.surface.boundary.wholeBoundary]
        exact ⟨e z,rfl⟩⟩
    ∀ (aF aS etaF etaS : ℝ),
      0 < aF → 0 < aS → 0 < etaF → 0 < etaS →
      etaF < epsF-aF → etaS < epsS-aS →
    let TF : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaF) etaF,isOpen_Ioo⟩
    let TS : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaS) etaS,isOpen_Ioo⟩
    ∀ (VF VS : TopologicalSpace.Opens ℝ)
      (rhoF : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥TF ↥VF ∞)
      (rhoS : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥TS ↥VS ∞),
      (VF : Set ℝ) ⊆ Ioo (0 : ℝ) 2 →
      (VS : Set ℝ) ⊆ Ioo (-2 : ℝ) 0 →
    ∀ (H : Circle × ℝ → E4), Injective H →
    let A := Circle × ↥(Icc (-1 : ℝ) 1)
    let F : A → E4 := fun p => H (p.1,p.2.val)
    let GF : Circle × ↥TF → E4 := fun p => H (p.1,(rhoF p.2 : ℝ))
    let GS : Circle × ↥TS → E4 := fun p => H (p.1,(rhoS p.2 : ℝ))
    let iF : SF.core.carrier → E4 := fun p => (FF.embedding p : E4)
    let iS : w.surface.core.carrier → E4 := fun p => v.embedding p
    let RF : Set SF.core.carrier := {p | fF p ≤ 1-aF}
    let RS : Set w.surface.core.carrier := {p | fS p ≤ 1-aS}
    let K : Set E4 := (iF '' RF ∪ range F) ∪ iS '' RS
    Disjoint (iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1/2 : ℝ)})
      (iF '' RF ∪ F '' {p : A | (1/2 : ℝ) ≤ p.2.val}) →
    (∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : SF.core.carrier),
      F (z,r) = iF p ↔ r.val = 1 ∧ p = curve fF bcF (qF z,aF)) →
    (∀ (z : Circle) (r : ↥(Icc (-1 : ℝ) 1)) (p : w.surface.core.carrier),
      F (z,r) = iS p ↔ r.val = -1 ∧ p = curve fS bcS (qS z,aS)) →
    (∀ p : Circle × ↥TF, 0 ≤ p.2.val →
      GF p = iF (curve fF bcF (qF p.1,aF+p.2.val))) →
    (∀ p : Circle × ↥TS, 0 ≤ p.2.val →
      GS p = iS (curve fS bcS (qS p.1,aS+p.2.val))) →
    (∀ p : Circle × ↥TF, p.2.val ≤ 0 →
      ∃ r : ↥(Icc (-1 : ℝ) 1), r.val = (rhoF p.2 : ℝ) ∧ GF p = F (p.1,r)) →
    (∀ p : Circle × ↥TS, p.2.val ≤ 0 →
      ∃ r : ↥(Icc (-1 : ℝ) 1), r.val = (rhoS p.2 : ℝ) ∧ GS p = F (p.1,r)) →
    let Sigma : Type u := ULift.{u} ↥K
    let iSigma : Sigma → E4 := fun p => p.down.val
    let CF : Set Sigma := iSigma ⁻¹' (iF '' {p | fF p < 1-aF})
    let CS : Set Sigma := iSigma ⁻¹' (iS '' {p | fS p < 1-aS})
    let AI : Set Sigma := iSigma ⁻¹' (F '' {p : A | -1 < p.2.val ∧ p.2.val < 1})
    let PF : Set Sigma := iSigma ⁻¹' range GF
    let PS : Set Sigma := iSigma ⁻¹' range GS
    (∀ p, GF p ∈ K) ∧ (∀ p, GS p ∈ K) ∧
      Disjoint CF CS ∧ Disjoint CF AI ∧ Disjoint CS AI ∧
      Disjoint CF PS ∧ Disjoint CS PF ∧ Disjoint PF PS := by
  dsimp only
  intro aF aS etaF etaS haF haS hetaF hetaS hsmallF hsmallS
  intro VF VS rhoF rhoS hVF hVS H hHinj
  intro hKdisjoint hEndpointF hEndpointS hGpositiveF hGpositiveS hGnegativeF hGnegativeS
  let SF := physicalPositiveSurface m hm
  let FF := physicalPositiveSeifertSurface m hm
  let fF := initialRelativeFunction (S := SF.core.carrier)
  let fS := initialRelativeFunction (S := w.surface.core.carrier)
  let bcF := core_boundary_conditions SF.core
  let bcS := core_boundary_conditions w.surface.core
  let TF : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaF) etaF,isOpen_Ioo⟩
  let TS : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaS) etaS,isOpen_Ioo⟩
  let qF : Circle → Boundary (S := SF.core.carrier) := fun z =>
    ⟨SF.boundary.map z, by
      rw [← SF.boundary.wholeBoundary]
      exact ⟨z,rfl⟩⟩
  let qS : Circle → Boundary (S := w.surface.core.carrier) := fun z =>
    ⟨w.surface.boundary.map (e z), by
      rw [← w.surface.boundary.wholeBoundary]
      exact ⟨e z,rfl⟩⟩
  let A := Circle × ↥(Icc (-1 : ℝ) 1)
  let F : A → E4 := fun p => H (p.1,p.2.val)
  let GF : Circle × ↥TF → E4 := fun p => H (p.1,(rhoF p.2 : ℝ))
  let GS : Circle × ↥TS → E4 := fun p => H (p.1,(rhoS p.2 : ℝ))
  let iF : SF.core.carrier → E4 := fun p => (FF.embedding p : E4)
  let iS : w.surface.core.carrier → E4 := fun p => v.embedding p
  let RF : Set SF.core.carrier := {p | fF p ≤ 1-aF}
  let RS : Set w.surface.core.carrier := {p | fS p ≤ 1-aS}
  let K : Set E4 := (iF '' RF ∪ range F) ∪ iS '' RS
  let capF : Set E4 := iF '' {p | fF p < 1-aF}
  let capS : Set E4 := iS '' {p | fS p < 1-aS}
  let annulus : Set E4 := F '' {p : A | -1 < p.2.val ∧ p.2.val < 1}
  have hRetained : Disjoint (iF '' RF) (iS '' RS) := by
    apply Set.disjoint_left.2
    intro y hyF hyS
    exact Set.disjoint_left.1 hKdisjoint (Or.inl hyS) (Or.inl hyF)
  have hValueF (p : Circle × ↥TF) (hp : 0 ≤ p.2.val) :
      fF (curve fF bcF (qF p.1,aF+p.2.val)) = 1-(aF+p.2.val) := by
    apply curve_value fF bcF
    have hup : p.2.val < etaF := p.2.property.2
    have hw := (collarWidth_spec fF bcF).2.1
    have hw0 := (collarWidth_spec fF bcF).1
    constructor <;> linarith
  have hValueS (p : Circle × ↥TS) (hp : 0 ≤ p.2.val) :
      fS (curve fS bcS (qS p.1,aS+p.2.val)) = 1-(aS+p.2.val) := by
    apply curve_value fS bcS
    have hup : p.2.val < etaS := p.2.property.2
    have hw := (collarWidth_spec fS bcS).2.1
    have hw0 := (collarWidth_spec fS bcS).1
    constructor <;> linarith
  have hMemF (p : Circle × ↥TF) : GF p ∈ K := by
    by_cases hs : 0 ≤ p.2.val
    · apply Or.inl
      apply Or.inl
      refine ⟨curve fF bcF (qF p.1,aF+p.2.val),?_,(hGpositiveF p hs).symm⟩
      change fF (curve fF bcF (qF p.1,aF+p.2.val)) ≤ 1-aF
      rw [hValueF p hs]
      linarith
    · obtain ⟨r,hr,hG⟩ := hGnegativeF p (le_of_lt (lt_of_not_ge hs))
      exact Or.inl (Or.inr ⟨(p.1,r),hG.symm⟩)
  have hMemS (p : Circle × ↥TS) : GS p ∈ K := by
    by_cases hs : 0 ≤ p.2.val
    · apply Or.inr
      refine ⟨curve fS bcS (qS p.1,aS+p.2.val),?_,(hGpositiveS p hs).symm⟩
      change fS (curve fS bcS (qS p.1,aS+p.2.val)) ≤ 1-aS
      rw [hValueS p hs]
      linarith
    · obtain ⟨r,hr,hG⟩ := hGnegativeS p (le_of_lt (lt_of_not_ge hs))
      exact Or.inl (Or.inr ⟨(p.1,r),hG.symm⟩)
  have hCapCap : Disjoint capF capS := by
    apply Set.disjoint_left.2
    rintro y ⟨x,hx,rfl⟩ ⟨z,hz,heq⟩
    have hxR : x ∈ RF := by
      change fF x ≤ 1-aF
      exact (show fF x < 1-aF from hx).le
    have hzR : z ∈ RS := by
      change fS z ≤ 1-aS
      exact (show fS z < 1-aS from hz).le
    exact Set.disjoint_left.1 hRetained ⟨x,hxR,rfl⟩ ⟨z,hzR,heq⟩
  have hCapAnnulusF : Disjoint capF annulus := by
    apply Set.disjoint_left.2
    rintro y ⟨x,hx,rfl⟩ ⟨p,hp,heq⟩
    have hr := ((hEndpointF p.1 p.2 x).mp heq).1
    exact (ne_of_lt hp.2) hr
  have hCapAnnulusS : Disjoint capS annulus := by
    apply Set.disjoint_left.2
    rintro y ⟨x,hx,rfl⟩ ⟨p,hp,heq⟩
    have hr := ((hEndpointS p.1 p.2 x).mp heq).1
    exact (ne_of_gt hp.1) hr
  have hCapOppositeF : Disjoint capF (range GS) := by
    apply Set.disjoint_left.2
    rintro y ⟨x,hx,rfl⟩ ⟨p,hp⟩
    by_cases hs : 0 ≤ p.2.val
    · have hSret : iF x ∈ iS '' RS := by
        refine ⟨curve fS bcS (qS p.1,aS+p.2.val),?_,?_⟩
        · change fS (curve fS bcS (qS p.1,aS+p.2.val)) ≤ 1-aS
          rw [hValueS p hs]
          linarith
        · exact (hGpositiveS p hs).symm.trans hp
      have hxR : x ∈ RF := by
        change fF x ≤ 1-aF
        exact (show fF x < 1-aF from hx).le
      exact Set.disjoint_left.1 hRetained ⟨x,hxR,rfl⟩ hSret
    · obtain ⟨r,hr,hG⟩ := hGnegativeS p (le_of_lt (lt_of_not_ge hs))
      have heq : F (p.1,r) = iF x := hG.symm.trans hp
      have hr1 := ((hEndpointF p.1 r x).mp heq).1
      have hrneg : (rhoS p.2 : ℝ) < 0 := (hVS (rhoS p.2).property).2
      linarith
  have hCapOppositeS : Disjoint capS (range GF) := by
    apply Set.disjoint_left.2
    rintro y ⟨x,hx,rfl⟩ ⟨p,hp⟩
    by_cases hs : 0 ≤ p.2.val
    · have hFret : iS x ∈ iF '' RF := by
        refine ⟨curve fF bcF (qF p.1,aF+p.2.val),?_,?_⟩
        · change fF (curve fF bcF (qF p.1,aF+p.2.val)) ≤ 1-aF
          rw [hValueF p hs]
          linarith
        · exact (hGpositiveF p hs).symm.trans hp
      have hxR : x ∈ RS := by
        change fS x ≤ 1-aS
        exact (show fS x < 1-aS from hx).le
      exact Set.disjoint_left.1 hRetained hFret ⟨x,hxR,rfl⟩
    · obtain ⟨r,hr,hG⟩ := hGnegativeF p (le_of_lt (lt_of_not_ge hs))
      have heq : F (p.1,r) = iS x := hG.symm.trans hp
      have hr1 := ((hEndpointS p.1 r x).mp heq).1
      have hrpos : 0 < (rhoF p.2 : ℝ) := (hVF (rhoF p.2).property).1
      linarith
  have hSeams : Disjoint (range GF) (range GS) := by
    apply Set.disjoint_left.2
    rintro y ⟨p,hp⟩ ⟨q,hq⟩
    have heq : (p.1,(rhoF p.2 : ℝ)) = (q.1,(rhoS q.2 : ℝ)) :=
      hHinj (hp.trans hq.symm)
    have hclock : (rhoF p.2 : ℝ) = (rhoS q.2 : ℝ) := congrArg Prod.snd heq
    have hp0 : 0 < (rhoF p.2 : ℝ) := (hVF (rhoF p.2).property).1
    have hq0 : (rhoS q.2 : ℝ) < 0 := (hVS (rhoS q.2).property).2
    linarith
  let Sigma : Type u := ULift.{u} ↥K
  let iSigma : Sigma → E4 := fun p => p.down.val
  have hPull (C D : Set E4) (h : Disjoint C D) :
      Disjoint (iSigma ⁻¹' C) (iSigma ⁻¹' D) := by
    apply Set.disjoint_left.2
    intro p hp hq
    exact Set.disjoint_left.1 h hp hq
  exact ⟨hMemF,hMemS,hPull _ _ hCapCap,hPull _ _ hCapAnnulusF,
    hPull _ _ hCapAnnulusS,hPull _ _ hCapOppositeF,hPull _ _ hCapOppositeS,
    hPull _ _ hSeams⟩

end KnotHolonomy.ProofExecution20261021.Task0304FiveFamilyNonedgeDisjointness
