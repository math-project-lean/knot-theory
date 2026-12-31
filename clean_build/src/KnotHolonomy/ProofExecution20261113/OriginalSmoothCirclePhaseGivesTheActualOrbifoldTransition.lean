import KnotHolonomy.ProofExecution20261113.OriginalCirclePhaseTransportsTheActualAdjointFrames
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.WithLp

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option maxHeartbeats 42000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Bundle Manifold
open scoped _root_.Topology Bundle Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open ASDAdjoint AdjointUnitaryConjugation
open OriginalCirclePhaseTransportsTheActualAdjointFrames

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothCirclePhaseGivesTheActualOrbifoldTransition

universe u

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}

/-- Use conjugation on the unit circle. The extension of the phase is only
assumed smooth as a complex-valued function on the prescribed set. -/
private theorem smoothWeights (W : Set (Model 4)) (h : Model 4 → Circle)
    (hh : ContDiffOn ℝ ∞ (fun z => (h z : ℂ)) W) (ell : ℕ) :
    ContDiffOn ℝ ∞ (fun z => ((h z ^ ell : Circle) : ℂ)) W ∧
    ContDiffOn ℝ ∞ (fun z => (((h z ^ ell)⁻¹ : Circle) : ℂ)) W := by
  have hp : ContDiffOn ℝ ∞ (fun z => ((h z ^ ell : Circle) : ℂ)) W :=
    hh.pow ell
  refine ⟨hp, ?_⟩
  apply (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hp).congr
  intro z _
  exact Circle.coe_inv_eq_conj (h z ^ ell)

/-- Both weighted coordinates may vary, including the vector to which
the action is applied. This permits two nested unitary evaluations. -/
private theorem smoothPair
    (W : Set (Model 4)) (a b : Model 4 → ℂ)
    (ha : ContDiffOn ℝ ∞ a W) (hb : ContDiffOn ℝ ∞ b W)
    (f g : Model 4 → SU2Model) (hf : ContDiffOn ℝ ∞ f W)
    (hg : ∀ z : Model 4, g z 0 = a z * f z 0 ∧ g z 1 = b z * f z 1) :
    ContDiffOn ℝ ∞ g W := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · apply (ha.mul ((contDiffOn_piLp 2).mp hf 0)).congr
    intro z _
    exact (hg z).1
  · apply (hb.mul ((contDiffOn_piLp 2).mp hf 1)).congr
    intro z _
    exact (hg z).2

private theorem smoothUnitary
    (W : Set (Model 4)) (h : Model 4 → Circle)
    (hh : ContDiffOn ℝ ∞ (fun z => (h z : ℂ)) W)
    (ell : ℕ) (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model) :
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    ∀ f : Model 4 → SU2Model, ContDiffOn ℝ ∞ f W →
      ContDiffOn ℝ ∞ (fun z => U (h z) (f z)) W ∧
      ContDiffOn ℝ ∞ (fun z => (U (h z)).symm (f z)) W := by
  intro hU hV f hf
  obtain ⟨hp, hn⟩ := smoothWeights W h hh ell
  exact ⟨smoothPair W _ _ hn hp f (fun z => U (h z) (f z)) hf
      (fun z => hU (h z) (f z)),
    smoothPair W _ _ hp hn f (fun z => (U (h z)).symm (f z)) hf
      (fun z => hV (h z) (f z))⟩

/-- Recover smoothness in the prescribed trace norm. Read an element as
a real operator on the underlying real space of the complex model. The
left inverse is continuous because the entire operator space is finite
dimensional. No identification of the two norms is needed. -/
private theorem smoothModel
    (W : Set (Model 4)) (f : Model 4 → AdjointModel)
    (hf : ∀ v : SU2Model,
      ContDiffOn ℝ ∞ (fun z => AdjointFiber.toEnd _ (f z) v) W) :
    ContDiffOn ℝ ∞ f W := by
  let read := (AdjointFiber.realEndInclusion SU2Model).toLinearMap
  have hinj : Function.Injective read := by
    intro A B hAB
    apply Subtype.ext
    change AdjointFiber.toEnd SU2Model A = AdjointFiber.toEnd SU2Model B
    apply ContinuousLinearMap.ext
    intro v
    exact congrArg (fun B : SU2Model →L[ℝ] SU2Model => B v) hAB
  obtain ⟨R, hR⟩ := read.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  have hread : ContDiffOn ℝ ∞ (fun z => read (f z)) W := by
    apply contDiffOn_clm_apply.mpr
    intro v
    exact hf v
  apply (R.toContinuousLinearMap.contDiff.comp_contDiffOn hread).congr
  intro z _
  exact (DFunLike.congr_fun hR (f z)).symm

/-- First fix a model element, then fix a complex vector. Both upgrades
to smooth operator families use the full finite-dimensional source. -/
private theorem smoothAction
    (W : Set (Model 4))
    (A : Model 4 → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (D : Model 4 → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (hD : ∀ f : Model 4 → SU2Model, ContDiffOn ℝ ∞ f W →
      ContDiffOn ℝ ∞ (fun z => D z (f z)) W ∧
      ContDiffOn ℝ ∞ (fun z => (D z).symm (f z)) W)
    (hA : ∀ (z : Model 4) (T : AdjointModel) (v : SU2Model),
      AdjointFiber.toEnd _ (A z T) v =
        D z (AdjointFiber.toEnd _ T ((D z).symm v))) :
    ContDiffOn ℝ ∞
      (fun z => (A z).toContinuousLinearEquiv.toContinuousLinearMap) W := by
  apply contDiffOn_clm_apply.mpr
  intro T
  apply smoothModel W (fun z => A z T)
  intro v
  have hInner : ContDiffOn ℝ ∞ (fun z => (D z).symm v) W :=
    (hD (fun _ => v) contDiffOn_const).2
  have hMiddle : ContDiffOn ℝ ∞
      (fun z => AdjointFiber.toEnd _ T ((D z).symm v)) W :=
    ((AdjointFiber.toEnd SU2Model T).restrictScalars ℝ).contDiff.comp_contDiffOn hInner
  apply (hD _ hMiddle).1.congr
  intro z _
  exact hA z T v

/-- The frame field of an existing chart determines its adjoint
isometry on every element, regardless of how the chart was built. -/
private theorem chartValue (E : FramedSU2Bundle.{u} d G)
    {ν : ℕ} {omega : ℝ} (C : OrbifoldChart E ν omega)
    (z : OffAxisSource (G := G) ν C.chart)
    (T : ASDAdjoint.Fiber E (coverPoint ν C.chart z)) :
    C.fiberIsometry z T =
      adjointConjugation E (coverPoint ν C.chart z) (C.unitaryFrame z) T := by
  apply Subtype.ext
  change AdjointFiber.toEnd SU2Model (C.fiberIsometry z T) =
    AdjointFiber.toEnd SU2Model
      (adjointConjugation E (coverPoint ν C.chart z) (C.unitaryFrame z) T)
  exact (C.frame_conjugation z T).trans (congrFun
    (adjointConjugation_full_value E (coverPoint ν C.chart z) (C.unitaryFrame z)) T).symm

/-- Supply the linear fields of the overlap as actual values. Restrict
both smoothness proofs to the same source, including axis points.
Only the comparison of physical frames is restricted to the complement. -/
private theorem makeOverlap
    (E : FramedSU2Bundle.{u} d G)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model)
    (L : Circle → AdjointModel ≃ₗᵢ[ℝ] AdjointModel)
    (W : Set (Model 4)) (h : Model 4 → Circle) :
    ContDiffOn ℝ ∞
      (fun z => (L (h z)).toContinuousLinearEquiv.toContinuousLinearMap) W →
    ContDiffOn ℝ ∞
      (fun z => (L (h z)).symm.toContinuousLinearEquiv.toContinuousLinearMap) W →
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        L c (adjointConjugation E q F T) =
          adjointConjugation E w H (hbase.symm ▸ T)) →
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E w,
        (L c).symm (adjointConjugation E w H T) =
          adjointConjugation E q F (hbase ▸ T)) →
    (∀ (ν : ℕ) (omega : ℝ) (C C' : OrbifoldChart E ν omega)
      (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart)
      (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z),
      (∀ v : E.Fiber (coverPoint ν C.chart z),
        C'.unitaryFrame w (hbase.symm ▸ v) = U (h z.val) (C.unitaryFrame z v)) →
      ∀ T : ASDAdjoint.Fiber E (coverPoint ν C.chart z),
        L (h z.val) (C.fiberIsometry z T) =
          C'.fiberIsometry w (hbase.symm ▸ T)) ∧
    ∀ (ν : ℕ) (omega : ℝ) (C C' : OrbifoldChart E ν omega)
      (e : OpenPartialHomeomorph (Model 4) (Model 4)),
      e.source ⊆ W →
      e.source ⊆ ASDGeometry.uniformizingSource G ν C.chart →
      e.target ⊆ ASDGeometry.uniformizingSource G ν C'.chart →
      ContDiffOn ℝ ∞ e e.source →
      ContDiffOn ℝ ∞ e.symm e.target →
      (∀ z ∈ e.source,
        ASDGeometry.uniformizingMap G ν C'.chart (e z) =
          ASDGeometry.uniformizingMap G ν C.chart z) →
      (∀ (z : OffAxisSource (G := G) ν C.chart)
        (w : OffAxisSource (G := G) ν C'.chart),
        z.val ∈ e.source → w.val = e z.val →
        ∀ (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z)
          (v : E.Fiber (coverPoint ν C.chart z)),
          C'.unitaryFrame w (hbase.symm ▸ v) = U (h z.val) (C.unitaryFrame z v)) →
      ∃ P : OrbifoldTransition E C C',
        P.change = e ∧ P.linear = (fun z => L (h z)) ∧
        ∀ (z : OffAxisSource (G := G) ν C.chart)
          (w : OffAxisSource (G := G) ν C'.chart),
          z.val ∈ e.source → w.val = e z.val →
          ∀ (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z)
            (T : ASDAdjoint.Fiber E (coverPoint ν C'.chart w)),
            (P.linear z.val).symm (C'.fiberIsometry w T) =
              C.fiberIsometry z (hbase ▸ T) := by
  intro hs hi hMove hBack
  have hChart :
    (∀ (ν : ℕ) (omega : ℝ) (C C' : OrbifoldChart E ν omega)
      (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart)
      (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z),
      (∀ v : E.Fiber (coverPoint ν C.chart z),
        C'.unitaryFrame w (hbase.symm ▸ v) = U (h z.val) (C.unitaryFrame z v)) →
      ∀ T : ASDAdjoint.Fiber E (coverPoint ν C.chart z),
        L (h z.val) (C.fiberIsometry z T) =
          C'.fiberIsometry w (hbase.symm ▸ T)) := by
    intro ν omega C C' z w hbase hFrame T
    rw [chartValue E C z T, chartValue E C' w (hbase.symm ▸ T)]
    exact hMove (h z.val) _ _ hbase (C.unitaryFrame z) (C'.unitaryFrame w) hFrame T
  refine ⟨hChart, ?_⟩
  intro ν omega C C' e hW hSource hTarget he he' hbase hFrame
  let P : OrbifoldTransition E C C' :=
    { change := e
      source_subset := hSource
      target_subset := hTarget
      smooth := he
      smooth_inverse := he'
      base_agreement := hbase
      linear := fun z => L (h z)
      linear_smooth := hs.mono hW
      linear_inverse_smooth := hi.mono hW
      actual_transition := fun z w hz hw hb T =>
        hChart ν omega C C' z w hb (hFrame z w hz hw hb) T }
  refine ⟨P, rfl, rfl, ?_⟩
  intro z w hz hw hb T
  rw [chartValue E C' w T, chartValue E C z (hb ▸ T)]
  exact hBack (h z.val) _ _ hb (C.unitaryFrame z) (C'.unitaryFrame w)
    (hFrame z w hz hw hb) T

theorem smoothCirclePhaseGivesTheActualOrbifoldTransition :
∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q₀ : ASDGeometry.Complement G)
    (F₀ : E.Fiber q₀ ≃ₗᵢ[ℂ] SU2Model) (ell : ℕ)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    ∀ (W : Set (Model 4)) (h : Model 4 → Circle),
    ContDiffOn ℝ ∞ (fun z => (h z : ℂ)) W →
    let L := fun c : Circle => (adjointConjugation E q₀ F₀).symm.trans
      (adjointConjugation E q₀ (F₀.trans (U c)))
    ContDiffOn ℝ ∞
      (fun z => (L (h z)).toContinuousLinearEquiv.toContinuousLinearMap) W ∧
    ContDiffOn ℝ ∞
      (fun z => (L (h z)).symm.toContinuousLinearEquiv.toContinuousLinearMap) W ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        L c (adjointConjugation E q F T) =
          adjointConjugation E w H (hbase.symm ▸ T)) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E w,
        (L c).symm (adjointConjugation E w H T) =
          adjointConjugation E q F (hbase ▸ T)) ∧
    (∀ (ν : ℕ) (omega : ℝ) (C C' : OrbifoldChart E ν omega)
      (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart)
      (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z),
      (∀ v : E.Fiber (coverPoint ν C.chart z),
        C'.unitaryFrame w (hbase.symm ▸ v) = U (h z.val) (C.unitaryFrame z v)) →
      ∀ T : ASDAdjoint.Fiber E (coverPoint ν C.chart z),
        L (h z.val) (C.fiberIsometry z T) =
          C'.fiberIsometry w (hbase.symm ▸ T)) ∧
    ∀ (ν : ℕ) (omega : ℝ) (C C' : OrbifoldChart E ν omega)
      (e : OpenPartialHomeomorph (Model 4) (Model 4)),
      e.source ⊆ W →
      e.source ⊆ ASDGeometry.uniformizingSource G ν C.chart →
      e.target ⊆ ASDGeometry.uniformizingSource G ν C'.chart →
      ContDiffOn ℝ ∞ e e.source →
      ContDiffOn ℝ ∞ e.symm e.target →
      (∀ z ∈ e.source,
        ASDGeometry.uniformizingMap G ν C'.chart (e z) =
          ASDGeometry.uniformizingMap G ν C.chart z) →
      (∀ (z : OffAxisSource (G := G) ν C.chart)
        (w : OffAxisSource (G := G) ν C'.chart),
        z.val ∈ e.source → w.val = e z.val →
        ∀ (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z)
          (v : E.Fiber (coverPoint ν C.chart z)),
          C'.unitaryFrame w (hbase.symm ▸ v) = U (h z.val) (C.unitaryFrame z v)) →
      ∃ P : OrbifoldTransition E C C',
        P.change = e ∧ P.linear = (fun z => L (h z)) ∧
        ∀ (z : OffAxisSource (G := G) ν C.chart)
          (w : OffAxisSource (G := G) ν C'.chart),
          z.val ∈ e.source → w.val = e z.val →
          ∀ (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z)
            (T : ASDAdjoint.Fiber E (coverPoint ν C'.chart w)),
            (P.linear z.val).symm (C'.fiberIsometry w T) =
              C.fiberIsometry z (hbase ▸ T) := by
  intro K d G E q₀ F₀ ell U hU hV W h hh
  let L := fun c : Circle => (adjointConjugation E q₀ F₀).symm.trans
    (adjointConjugation E q₀ (F₀.trans (U c)))
  obtain ⟨hRead, hBack, _, hMove, hReverse, _⟩ :=
    circlePhaseTransportsTheActualAdjointFrames E q₀ F₀ ell U hU hV
  have hu := smoothUnitary W h hh ell U hU hV
  have hs : ContDiffOn ℝ ∞
      (fun z => (L (h z)).toContinuousLinearEquiv.toContinuousLinearMap) W :=
    smoothAction W (fun z => L (h z)) (fun z => U (h z)) hu
      (fun z T v => hRead (h z) T v)
  have hi : ContDiffOn ℝ ∞
      (fun z => (L (h z)).symm.toContinuousLinearEquiv.toContinuousLinearMap) W :=
    smoothAction W (fun z => (L (h z)).symm) (fun z => (U (h z)).symm)
      (fun f hf => ⟨(hu f hf).2, (hu f hf).1⟩)
      (fun z T v => hBack (h z) T v)
  exact ⟨hs, hi, hMove, hReverse, makeOverlap E U L W h hs hi hMove hReverse⟩

private theorem checkedExpected :
  ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
    (E : FramedSU2Bundle.{u} d G) (q₀ : ASDGeometry.Complement G)
    (F₀ : E.Fiber q₀ ≃ₗᵢ[ℂ] SU2Model) (ell : ℕ)
    (U : Circle → SU2Model ≃ₗᵢ[ℂ] SU2Model),
    (∀ (c : Circle) (v : SU2Model),
      U c v 0 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 0 ∧
      U c v 1 = ((c ^ ell : Circle) : ℂ) * v 1) →
    (∀ (c : Circle) (v : SU2Model),
      (U c).symm v 0 = ((c ^ ell : Circle) : ℂ) * v 0 ∧
      (U c).symm v 1 = (((c ^ ell)⁻¹ : Circle) : ℂ) * v 1) →
    ∀ (W : Set (Model 4)) (h : Model 4 → Circle),
    ContDiffOn ℝ ∞ (fun z => (h z : ℂ)) W →
    let L := fun c : Circle => (adjointConjugation E q₀ F₀).symm.trans
      (adjointConjugation E q₀ (F₀.trans (U c)))
    ContDiffOn ℝ ∞
      (fun z => (L (h z)).toContinuousLinearEquiv.toContinuousLinearMap) W ∧
    ContDiffOn ℝ ∞
      (fun z => (L (h z)).symm.toContinuousLinearEquiv.toContinuousLinearMap) W ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E q,
        L c (adjointConjugation E q F T) =
          adjointConjugation E w H (hbase.symm ▸ T)) ∧
    (∀ (c : Circle) (q w : ASDGeometry.Complement G) (hbase : w = q)
      (F : E.Fiber q ≃ₗᵢ[ℂ] SU2Model) (H : E.Fiber w ≃ₗᵢ[ℂ] SU2Model),
      (∀ v : E.Fiber q, H (hbase.symm ▸ v) = U c (F v)) →
      ∀ T : ASDAdjoint.Fiber E w,
        (L c).symm (adjointConjugation E w H T) =
          adjointConjugation E q F (hbase ▸ T)) ∧
    (∀ (ν : ℕ) (omega : ℝ) (C C' : OrbifoldChart E ν omega)
      (z : OffAxisSource (G := G) ν C.chart)
      (w : OffAxisSource (G := G) ν C'.chart)
      (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z),
      (∀ v : E.Fiber (coverPoint ν C.chart z),
        C'.unitaryFrame w (hbase.symm ▸ v) = U (h z.val) (C.unitaryFrame z v)) →
      ∀ T : ASDAdjoint.Fiber E (coverPoint ν C.chart z),
        L (h z.val) (C.fiberIsometry z T) =
          C'.fiberIsometry w (hbase.symm ▸ T)) ∧
    ∀ (ν : ℕ) (omega : ℝ) (C C' : OrbifoldChart E ν omega)
      (e : OpenPartialHomeomorph (Model 4) (Model 4)),
      e.source ⊆ W →
      e.source ⊆ ASDGeometry.uniformizingSource G ν C.chart →
      e.target ⊆ ASDGeometry.uniformizingSource G ν C'.chart →
      ContDiffOn ℝ ∞ e e.source →
      ContDiffOn ℝ ∞ e.symm e.target →
      (∀ z ∈ e.source,
        ASDGeometry.uniformizingMap G ν C'.chart (e z) =
          ASDGeometry.uniformizingMap G ν C.chart z) →
      (∀ (z : OffAxisSource (G := G) ν C.chart)
        (w : OffAxisSource (G := G) ν C'.chart),
        z.val ∈ e.source → w.val = e z.val →
        ∀ (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z)
          (v : E.Fiber (coverPoint ν C.chart z)),
          C'.unitaryFrame w (hbase.symm ▸ v) = U (h z.val) (C.unitaryFrame z v)) →
      ∃ P : OrbifoldTransition E C C',
        P.change = e ∧ P.linear = (fun z => L (h z)) ∧
        ∀ (z : OffAxisSource (G := G) ν C.chart)
          (w : OffAxisSource (G := G) ν C'.chart),
          z.val ∈ e.source → w.val = e z.val →
          ∀ (hbase : coverPoint ν C'.chart w = coverPoint ν C.chart z)
            (T : ASDAdjoint.Fiber E (coverPoint ν C'.chart w)),
            (P.linear z.val).symm (C'.fiberIsometry w T) =
              C.fiberIsometry z (hbase ▸ T) := smoothCirclePhaseGivesTheActualOrbifoldTransition.{u}

end KnotHolonomy.ProofExecution20261113.OriginalSmoothCirclePhaseGivesTheActualOrbifoldTransition
