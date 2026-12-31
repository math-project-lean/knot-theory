import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Choose
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenReferenceCoreCoverRows
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryCompactScalarNativeRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002GivenNativeCutoffCommutator
import Pro002V004.OriginalSameFrameCutoffReads

/- BEGIN preserved actual finite refinement unit OriginalFiniteBodySquareRefinement.lean -/
section
noncomputable section
open Set Function
open scoped BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

namespace Pro002V004.OriginalFiniteBodySquareRefinement
universe u

/-- Flatten actual finite refinements of the original body atoms while
retaining the two original end cutoffs verbatim. The original body index
is exported so every supplied physical-cell certificate remains attached
to the same refined cutoff. -/
theorem same_finite_body_square_refinements_preserve_the_original_two_end_partition
    (P : Type u) (q : ℕ) (chi : (Fin q ⊕ Bool) → P → ℝ)
    (Cell : Fin q → Set P → (P → ℝ) → Prop)
    (hSquare : ∀ p : P,∑ i : Fin q ⊕ Bool,(chi i p)^2 = 1)
    (hRefine : ∀ j : Fin q,∃ (n : ℕ) (V : Fin n → Set P) (psi : Fin n → P → ℝ),
      (∀ k : Fin n,Cell j (V k) (psi k)) ∧
      (∀ p : P,∑ k : Fin n,(psi k p)^2 = (chi (.inl j) p)^2)) :
    ∃ (q' : ℕ) (V' : Fin q' → Set P) (chi' : (Fin q' ⊕ Bool) → P → ℝ)
      (parent : Fin q' → Fin q),
      (∀ e : Bool,chi' (.inr e) = chi (.inr e)) ∧
      (∀ k : Fin q',Cell (parent k) (V' k) (chi' (.inl k))) ∧
      (∀ p : P,∑ i : Fin q' ⊕ Bool,(chi' i p)^2 = 1) ∧
      (∀ (k : Fin q') (p : P),chi (.inl (parent k)) p = 0 → chi' (.inl k) p = 0) := by
  classical
  choose n V psi hCell hPart using hRefine
  let I := (j : Fin q) × Fin (n j)
  let q' := Fintype.card I
  let e : Fin q' ≃ I := (Fintype.equivFin I).symm
  let V' := fun k : Fin q' => V (e k).1 (e k).2
  let body := fun k : Fin q' => psi (e k).1 (e k).2
  let chi' : (Fin q' ⊕ Bool) → P → ℝ := Sum.elim body (fun b => chi (.inr b))
  let parent := fun k : Fin q' => (e k).1
  have hBodySum (p : P) : (∑ k : Fin q',(body k p)^2) =
      ∑ j : Fin q,(chi (.inl j) p)^2 := by
    calc
      (∑ k : Fin q',(body k p)^2) =
          ∑ a : I,(psi a.1 a.2 p)^2 := e.sum_comp (fun a : I => (psi a.1 a.2 p)^2)
      _ = ∑ j : Fin q,∑ k : Fin (n j),(psi j k p)^2 := Fintype.sum_sigma _
      _ = ∑ j : Fin q,(chi (.inl j) p)^2 := Finset.sum_congr rfl (fun j _ => hPart j p)
  refine ⟨q',V',chi',parent,(fun _ => rfl),(fun k => hCell (e k).1 (e k).2),?_,?_⟩
  · intro p
    calc
      (∑ i : Fin q' ⊕ Bool,(chi' i p)^2) =
          (∑ k : Fin q',(body k p)^2)+(∑ b : Bool,(chi (.inr b) p)^2) :=
        Fintype.sum_sum_type _
      _ = (∑ j : Fin q,(chi (.inl j) p)^2)+(∑ b : Bool,(chi (.inr b) p)^2) := by
        rw [hBodySum]
      _ = ∑ i : Fin q ⊕ Bool,(chi i p)^2 :=
        (Fintype.sum_sum_type (fun i : Fin q ⊕ Bool => (chi i p)^2)).symm
      _ = 1 := hSquare p
  · intro k p hZero
    have hSum : (∑ l : Fin (n (e k).1),(psi (e k).1 l p)^2) = 0 := by
      rw [hPart (e k).1 p,hZero,zero_pow (by decide : 2 ≠ 0)]
    have hLe : (psi (e k).1 (e k).2 p)^2 ≤
        ∑ l : Fin (n (e k).1),(psi (e k).1 l p)^2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (psi (e k).1 l p)) (Finset.mem_univ _)
    rw [hSum] at hLe
    exact sq_eq_zero_iff.mp (le_antisymm hLe (sq_nonneg _))

end Pro002V004.OriginalFiniteBodySquareRefinement

end -- original noncomputable section
end -- isolated unit
/- END preserved actual finite refinement unit -/

/- BEGIN preserved actual finite refinement unit OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometry.lean -/
section
noncomputable section
open Set Function Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDMeasuredPRO002RetainedGeometryWithEndStart
open OriginalASDRegularSourcePRO002OrdinaryGivenCellRefinement
open OriginalASDRegularSourcePRO002OrdinaryCompactScalarNativeRefinement
open OriginalASDMeasuredPRO002ActualOrdinarySquareRefinement
open Pro002V004.OriginalFiniteBodySquareRefinement
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 250000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometry
universe u

/-- The retained actual axis atoms and the fixed supplied ordinary chart
family give one finite square partition with the original two end cutoffs.
Every ordinary atom is supported in its very same normalized physical cell.
The scalar refinements use their original full-axis orbifold lifts. -/
theorem same_retained_axis_and_given_ordinary_cells_supply_one_actual_square_partition
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions)
    (delta : ℝ) (hDelta : 0 < delta) (hDelta16 : delta < 1/16) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ a : P,IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧
        ∀ z ∈ Uhat a,(extChartAt (𝓡 4) a) a+L a z ∈ (extChartAt (𝓡 4) a).target) →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∃ (q : ℕ) (V : Fin q → Set P) (chi : (Fin q ⊕ Bool) → P → ℝ),
      (∀ j : Fin q,IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
      (∀ p : P,(∃ j : Fin q,p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
      (∀ i : Fin q ⊕ Bool,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i) ∧
        ∀ p : P,0 ≤ chi i p ∧ chi i p ≤ 1) ∧
      (∀ p : P,∑ i : Fin q ⊕ Bool,(chi i p)^2 = 1) ∧
      (∀ j : Fin q,tsupport (chi (.inl j)) ⊆ V j) ∧
      (∀ e : Bool,tsupport (chi (.inr e)) ⊆ endRegion e) ∧
      (∀ e p,p ∈ endRegion e → (3 : ℝ) ≤ r e p →
        chi (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool,i ≠ .inr e → chi i p = 0) ∧
      (∀ i : Fin q ⊕ Bool,ASDDomains.OrbifoldScalar S.bundle S.atlas (chi i)) ∧
      (∀ j : Fin q,
        ActualAxisCutoffOnRetainedCell S delta (chi (.inl j)) ∨
        ∃ (a : P) (O Kc : Set (Model 4)),
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
          IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport (chi (.inl j)) ∧
          tsupport (chi (.inl j)) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
              ((extChartAt (𝓡 4) a) a+L a z)) '' Kc) ∧
      (∀ e p,chi (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro L Uhat hCells endRegion r hRegion hR
  obtain ⟨q,V,chi,hV,hCover,hChi,hSquare,hBody,hEnd,hTail,
      _hProvenance,_hLifts,hOrb,hKinds,hEndStart⟩ :=
    OriginalASDMeasuredPRO002RetainedGeometryWithEndStart.same_original_geometry_retains_actual_axis_cells_and_ordinary_compact_support
      S delta hDelta hDelta16 hGeom endRegion r hRegion hR
  let Ordinary := fun psi : P → ℝ => ∃ (a : P) (O Kc : Set (Model 4)),
    IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
    IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport psi ∧
    tsupport psi ⊆ (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
      ((extChartAt (𝓡 4) a) a+L a z)) '' Kc
  let Cell := fun (_j : Fin q) (W : Set P) (psi : P → ℝ) =>
    IsOpen W ∧ IsCompact (closure ((fun p : P => p.val) '' W)) ∧
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ psi ∧ (∀ p : P,0 ≤ psi p ∧ psi p ≤ 1) ∧
    tsupport psi ⊆ W ∧ ASDDomains.OrbifoldScalar S.bundle S.atlas psi ∧
    (ActualAxisCutoffOnRetainedCell S delta psi ∨ Ordinary psi)
  have hRefine (j : Fin q) :
      ∃ (n : ℕ) (W : Fin n → Set P) (psi : Fin n → P → ℝ),
        (∀ k : Fin n,Cell j (W k) (psi k)) ∧
        (∀ p : P,∑ k : Fin n,(psi k p)^2 = (chi (.inl j) p)^2) := by
    rcases hKinds j with hAxis | hCompact
    · refine ⟨1,(fun _ => V j),(fun _ => chi (.inl j)),?_,?_⟩
      · intro k
        exact ⟨(hV j).1,(hV j).2,(hChi (.inl j)).1,(hChi (.inl j)).2,
          hBody j,hOrb (.inl j),Or.inl hAxis⟩
      · intro p
        simp only [Fin.sum_univ_one]
    · obtain ⟨n,anchor,O,Kc,W,rho,hData,_hSubcover,hPart⟩ :=
        same_given_ordinary_cells_have_a_finite_actual_compact_refinement
          G L Uhat hCells (tsupport (chi (.inl j))) hCompact
      have hRho (k : Fin n) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (rho k) ∧
          HasCompactSupport (rho k) ∧ ∀ p : P,0 ≤ rho k p := by
        rcases hData k with ⟨_,_,_,_,_,_,_,_,_,hSmooth,hC,_,_,hUnit⟩
        exact ⟨hSmooth,hC,fun p => (hUnit p).1⟩
      obtain ⟨_hD,_hLam,hCutoff⟩ :=
        same_actual_finite_scalar_refinement_preserves_the_given_cutoff_square
          (𝓡 4) n rho hRho
      obtain ⟨hPsi,hPsiSquare⟩ :=
        hCutoff (chi (.inl j)) (hChi (.inl j)).1 (hChi (.inl j)).2 hPart
      let denominator := fun p : P =>
        (∑ k : Fin n,(rho k p)^2)+(1-∑ k : Fin n,rho k p)^2
      let psi := fun (k : Fin n) (p : P) =>
        chi (.inl j) p*(rho k p/Real.sqrt (denominator p))
      refine ⟨n,W,psi,?_,hPsiSquare⟩
      intro k
      rcases hData k with ⟨hO,hCO,hOU,hKC,hKO,hW,_haW,hCW,_hWPhysical,
        _hRhoSmooth,_hRhoCompact,hRhoSupport,hRhoPhysical,_hUnit⟩
      rcases hPsi k with ⟨hSmooth,hC,_hOriginal,hSupport,hBounds⟩
      have hAmbientCompact : IsCompact (closure ((fun p : P => p.val) '' W k)) :=
        (hCW.image continuous_subtype_val).closure_of_subset
          (by
            rintro p ⟨x,hx,rfl⟩
            exact ⟨x,subset_closure hx,rfl⟩)
      refine ⟨hW,hAmbientCompact,hSmooth,hBounds,hSupport.trans hRhoSupport,
        same_original_compact_smooth_scalar_has_its_actual_orbifold_lifts S (psi k) hSmooth hC,
        Or.inr ?_⟩
      exact ⟨anchor k,O k,Kc k,hO,hCO,hOU,hKC,hKO,hC,hSupport.trans hRhoPhysical⟩
  obtain ⟨q',V',chi',parent,hEnds,hData,hSquare',hZero⟩ :=
    same_finite_body_square_refinements_preserve_the_original_two_end_partition
      P q chi Cell hSquare hRefine
  have hV' (k : Fin q') : IsOpen (V' k) ∧
      IsCompact (closure ((fun p : P => p.val) '' V' k)) :=
    ⟨(hData k).1,(hData k).2.1⟩
  have hBody' (k : Fin q') : tsupport (chi' (.inl k)) ⊆ V' k := (hData k).2.2.2.2.1
  have hEnd' (e : Bool) : tsupport (chi' (.inr e)) ⊆ endRegion e := by
    rw [hEnds e]
    exact hEnd e
  have hCover' (p : P) : (∃ k : Fin q',p ∈ V' k) ∨
      p ∈ endRegion false ∨ p ∈ endRegion true := by
    by_cases he0 : p ∈ endRegion false
    · exact Or.inr (Or.inl he0)
    by_cases he1 : p ∈ endRegion true
    · exact Or.inr (Or.inr he1)
    by_cases hb : ∃ k : Fin q',p ∈ V' k
    · exact Or.inl hb
    have hAll (i : Fin q' ⊕ Bool) : chi' i p = 0 := by
      cases i with
      | inl k =>
        exact image_eq_zero_of_notMem_tsupport (fun hp => hb ⟨k,hBody' k hp⟩)
      | inr e =>
        apply image_eq_zero_of_notMem_tsupport
        intro hp
        have he := hEnd' e hp
        cases e
        · exact he0 he
        · exact he1 he
    have hf : (0 : ℝ) = 1 := by
      simpa only [hAll,zero_pow (by decide : 2 ≠ 0),Finset.sum_const_zero] using hSquare' p
    exact (zero_ne_one hf).elim
  have hSmooth' (i : Fin q' ⊕ Bool) : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi' i) ∧
      ∀ p : P,0 ≤ chi' i p ∧ chi' i p ≤ 1 := by
    cases i with
    | inl k => exact ⟨(hData k).2.2.1,(hData k).2.2.2.1⟩
    | inr e => rw [hEnds e]; exact hChi (.inr e)
  have hTail' (e : Bool) (p : P) (hp : p ∈ endRegion e) (ht : (3 : ℝ) ≤ r e p) :
      chi' (.inr e) p = 1 ∧ ∀ i : Fin q' ⊕ Bool,i ≠ .inr e → chi' i p = 0 := by
    have hOld := hTail e p hp
      (by simpa only [show (1 : ℝ)+2=3 by norm_num] using ht)
    refine ⟨?_,?_⟩
    · rw [hEnds e]
      exact hOld.1
    · intro i hi
      cases i with
      | inl k => exact hZero k p (hOld.2 (.inl (parent k)) (by intro h; cases h))
      | inr b =>
        rw [hEnds b]
        apply hOld.2 (.inr b)
        intro h
        exact hi (congrArg Sum.inr (Sum.inr.inj h))
  have hOrb' (i : Fin q' ⊕ Bool) : ASDDomains.OrbifoldScalar S.bundle S.atlas (chi' i) := by
    cases i with
    | inl k => exact (hData k).2.2.2.2.2.1
    | inr e => rw [hEnds e]; exact hOrb (.inr e)
  refine ⟨q',V',chi',hV',hCover',hSmooth',hSquare',hBody',hEnd',hTail',hOrb',?_,?_⟩
  · intro k
    exact (hData k).2.2.2.2.2.2
  · intro e p hp
    rw [hEnds e] at hp
    exact hEndStart e p hp

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometry

end -- original noncomputable section
end -- isolated unit
/- END preserved actual finite refinement unit -/

/- BEGIN preserved actual finite refinement unit OriginalASDMeasuredPRO002ActualRetainedRefinedNativeCutoffs.lean -/
section
noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle ContinuousLinearMap
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open OriginalASDSelectedSourceUsesItsActualFrames
open OriginalASDRegularSourcePRO002OrdinaryAxisRetainedGeometry
open OriginalASDRegularSourcePRO002RealizationDifferentialRows
open OriginalASDRegularSourcePRO002RealizationNativeSubmodules
open OriginalASDRegularSourcePRO002RealizationReferenceCore
open OriginalASDRegularSourcePRO002NativeCutoffRows
open OriginalASDRegularSourcePRO002PartitionBounds
open OriginalASDRegularSourcePRO002OrdinaryNativeCutoffUniqueness
open OriginalASDMeasuredPRO002ActualRetainedRefinedBodyGeometry
open OriginalASDMeasuredPRO002GivenNativeCutoffCommutator
open Pro002V004.OriginalSameFrameCutoffReads
open scoped Topology ContDiff Manifold ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedRefinedNativeCutoffs
universe u v

/-- The one refined physical body partition supplies actual source and
target cutoffs on the original IX/IY, one literal compact sharp factor per
cutoff, and the actual reference commutator. The regular reference core
outputs and the actual original measured frame are invoked here. -/
theorem same_refined_physical_partition_has_its_original_native_maps_and_sharp_rows
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hFrame : ActualSourceFrameReads S)
    (hNu : 0 < nu) (hGeom : S.GeometryConditions)
    (delta : ℝ) (hDelta : 0 < delta) (hDelta16 : delta < 1/16) :
    let G := S.completion
    let P := ASDGeometry.Complement G
    letI := G.ambientT2
    letI := G.ambientSecondCountable
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    letI : MeasurableSpace P := borel P
    let mu := S.measure
    let H := Lp (EuclideanSpace ℝ (Fin 12)) 2 mu
    let XT := ASDLinearization.SourceSpace mu 1
    let YT := ASDLinearization.TargetSpace mu 1
    let Core := ASDLinearization.InputCore S.bundle S.adjoint S.atlas S.metricData.metric
      mu S.reference S.nativeAdjoint 1
    let jet := ASDDomains.jetMap S.bundle S.adjoint S.atlas S.metricData.metric mu
      S.reference.val.val S.nativeAdjoint 1 1
    let nativeRead := fun (y : YT) (p : P) => WithLp.toLp 2
      ((WithLp.ofLp y).1 0 p,(WithLp.ofLp y).2 0 p)
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ S.weight → (∀ p,0 < S.weight p) →
    ∀ (SX : Submodule ℝ XT) (TY : Submodule ℝ YT)
      (hSX : (SX : Set XT) = ASDLinearization.SourceSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (hTY : (TY : Set YT) = ASDLinearization.TargetSet S.bundle S.adjoint S.atlas
        S.metricData.metric mu S.reference S.nativeAdjoint 1)
      (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
      (IX : X ≃L[ℝ] SX) (IY : H ≃L[ℝ] TY) (value : X →L[ℝ] H)
      (sourceIndex : CovariantSobolev.JetIndex (n := 4)
        (r := ASDDomains.coefficientDimension) 1 0 ≃ Fin 12)
      (targetFrame : P → EuclideanSpace ℝ (Fin 12) →ₗᵢ[ℝ] NativePointRows),
      Function.Injective value →
      (∀ x : X,(fun p => value x p) =ᵐ[mu] fun p =>
        (WithLp.toLp 2 (fun j : Fin 12 => ((IX x : XT) 0 p) (sourceIndex.symm j)) :
          EuclideanSpace ℝ (Fin 12))) →
      (∀ y : H,nativeRead (IY y) =ᵐ[mu] fun p => targetFrame p (y p)) →
    ∀ (isR : Bool → Prop),
      KnotHolonomy.ContractRevision20261020.ASDSetup.Raw.RegularEndWeightConditions S isR →
    ∀ (endRegion : Bool → Set P) (r : Bool → P → ℝ),
      (∀ e,IsOpen (endRegion e)) →
      (∀ e p,p ∈ endRegion e ↔
        ∃ (z : UnitS3 × Completion.PositiveTime)
          (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
          1 < z.2.val ∧ ASDGeometry.endPoint G e z hz = p) →
      (∀ (e : Bool) (z : UnitS3 × Completion.PositiveTime)
        (hz : ASDGeometry.openEndMap (d := disk) e z ∉ Set.range (Completion.surfaceMap disk)),
        1 < z.2.val → r e (ASDGeometry.endPoint G e z hz) = z.2.val) →
    ∀ (Pref : X →L[ℝ] H),
      ASDLinearization.Realizes S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 SX TY
        (IY.toContinuousLinearMap.comp (Pref.comp IX.symm.toContinuousLinearMap)) →
    ∀ (L : P → Model 4 ≃L[ℝ] Model 4) (Uhat : P → Set (Model 4)),
      (∀ a : P,IsOpen (Uhat a) ∧ (0 : Model 4) ∈ Uhat a ∧
        ∀ z ∈ Uhat a,(extChartAt (𝓡 4) a) a+L a z ∈ (extChartAt (𝓡 4) a).target) →
    ∃ (q : ℕ) (V : Fin q → Set P) (chi : (Fin q ⊕ Bool) → P → ℝ),
      (∀ j : Fin q,IsOpen (V j) ∧ IsCompact (closure ((fun p : P => p.val) '' V j))) ∧
      (∀ p : P,(∃ j : Fin q,p ∈ V j) ∨ p ∈ endRegion false ∨ p ∈ endRegion true) ∧
      (∀ i : Fin q ⊕ Bool,ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ (chi i) ∧
        ∀ p : P,0 ≤ chi i p ∧ chi i p ≤ 1) ∧
      (∀ p : P,∑ i : Fin q ⊕ Bool,(chi i p)^2 = 1) ∧
      (∀ j : Fin q,tsupport (chi (.inl j)) ⊆ V j) ∧
      (∀ e : Bool,tsupport (chi (.inr e)) ⊆ endRegion e) ∧
      (∀ e p,p ∈ endRegion e → (3 : ℝ) ≤ r e p →
        chi (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool,i ≠ .inr e → chi i p = 0) ∧
      (∀ i : Fin q ⊕ Bool,ASDDomains.OrbifoldScalar S.bundle S.atlas (chi i)) ∧
      (∀ j : Fin q,
        ActualAxisCutoffOnRetainedCell S delta (chi (.inl j)) ∨
        ∃ (a : P) (O Kc : Set (Model 4)),
          IsOpen O ∧ IsCompact (closure O) ∧ closure O ⊆ Uhat a ∧
          IsCompact Kc ∧ Kc ⊆ O ∧ HasCompactSupport (chi (.inl j)) ∧
          tsupport (chi (.inl j)) ⊆
            (fun z : Model 4 => (extChartAt (𝓡 4) a).symm
              ((extChartAt (𝓡 4) a) a+L a z)) '' Kc) ∧
      (∀ e p,chi (.inr e) p ≠ 0 → p ∈ endRegion e ∧ 2 ≤ r e p) ∧
    ∃ (B : Set P) (M : (Fin q ⊕ Bool) → X →L[ℝ] X)
      (MY Dcut : (Fin q ⊕ Bool) → H →L[ℝ] H)
      (Jsharp : (Fin q ⊕ Bool) → X →L[ℝ] H),
      MeasurableSet B ∧ IsCompact (closure ((fun p : P => p.val) '' B)) ∧
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => value (M i x) p) =ᵐ[mu]
        fun p => chi i p • value x p) ∧
      (∀ (i : Fin q ⊕ Bool) (x : X),(fun p => (IX (M i x) : XT) 0 p) =ᵐ[mu]
        fun p => chi i p • (IX x : XT) 0 p) ∧
      (∀ (i : Fin q ⊕ Bool) (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun p => chi i p • b.val.val p) ∧
          (IX (M i x) : XT) = jet bchi) ∧
      (∀ (i : Fin q ⊕ Bool) (y : H),(fun p => MY i y p) =ᵐ[mu]
        fun p => chi i p • y p) ∧
      (∀ (i : Fin q ⊕ Bool) (y : H),nativeRead (IY (MY i y)) =ᵐ[mu]
        fun p => chi i p • nativeRead (IY y) p) ∧
      (∑ i : Fin q ⊕ Bool,(M i).comp (M i)) = ContinuousLinearMap.id ℝ X ∧
      (∑ i : Fin q ⊕ Bool,(MY i).comp (MY i)) = ContinuousLinearMap.id ℝ H ∧
      (∀ i : Fin q ⊕ Bool,IsCompactOperator (Jsharp i) ∧
        (∀ x : X,(fun p => Jsharp i x p) =ᵐ[mu] B.indicator (fun p => value x p)) ∧
        Pref.comp (M i) = (MY i).comp Pref+(Dcut i).comp (Jsharp i)) := by
  classical
  intro G P
  letI := G.ambientT2
  letI := G.ambientSecondCountable
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro mu H XT YT Core jet nativeRead hWeight hPositive SX TY hSX hTY X _ _
    IX IY value sourceIndex targetFrame hInjective hValue hTargetFrame isR hRegular
    endRegion r hOpen hRegion hR Pref hPref L Uhat hCells
  obtain ⟨q,V,chi,hV,hCover,hChi,hSquare,hBody,hEnd,hTail,hOrb,hKinds,hEndStart⟩ :=
    same_retained_axis_and_given_ordinary_cells_supply_one_actual_square_partition
      S hGeom delta hDelta hDelta16 L Uhat hCells endRegion r hRegion hR
  have hTail4 : ∀ e p,p ∈ endRegion e → (4 : ℝ) ≤ r e p →
      chi (.inr e) p = 1 ∧ ∀ i : Fin q ⊕ Bool,i ≠ .inr e → chi i p = 0 := by
    intro e p hp ht
    exact hTail e p hp (le_trans (by norm_num) ht)
  obtain ⟨B0,C,hB0,hCompact0,hC,hNorm⟩ :=
    same_actual_orbifold_partition_supplies_native_cutoff_norms
      S hGeom q chi endRegion r hRegion hR hChi hOrb hTail4
  have hOne (i : Fin q ⊕ Bool) : ∃ M : X →L[ℝ] X,
      (∀ x : X,(fun p => value (M x) p) =ᵐ[mu] fun p => chi i p • value x p) ∧
      (∀ (b : Core) (x : X),(IX x : XT) = jet b →
        ∃ bchi : Core,bchi.val.val = (fun p => chi i p • b.val.val p) ∧
          (IX (M x) : XT) = jet bchi) := by
    obtain ⟨MX,hMX,hMXRead⟩ :=
      same_original_low_target_supplies_the_actual_native_source_cutoff
        S hGeom TY hTY IY targetFrame hTargetFrame (chi i) (hChi i).1 (hOrb i)
          1 (2*C) (by norm_num) (by positivity) (hNorm i).1 (hNorm i).2.2.1 SX hSX
    obtain ⟨M,hM,hCore⟩ := same_native_cutoff_has_its_literal_action_on_the_supplied_original_X
      S SX hSX X IX sourceIndex value hValue (chi i) MX hMX hMXRead
    refine ⟨M,hM,?_⟩
    intro b x hx
    obtain ⟨bchi,hProduct,hMap⟩ := hCore b
    have hX : x = IX.symm (actualOriginalCoreInSourceSubmodule S 1 SX hSX b) := by
      apply IX.injective
      rw [IX.apply_symm_apply]
      exact Subtype.ext hx
    refine ⟨bchi,hProduct,?_⟩
    rw [hX,hMap,IX.apply_symm_apply]
    rfl
  choose M hM hMCore using hOne
  have hNativeZero (i : Fin q ⊕ Bool) :=
    same_indexed_value_cutoff_has_its_literal_native_zero_slot
      mu sourceIndex value (fun x p => (IX x : XT) 0 p) hValue (chi i) (M i) (hM i)
  obtain ⟨_hSum,hMapSum⟩ := same_actual_scalar_cutoffs_reconstruct_the_original_source
    mu value hInjective chi hSquare M hM
  have hTarget (i : Fin q ⊕ Bool) : ∃ MY : H →L[ℝ] H,
      ∀ y : H,(fun p => MY y p) =ᵐ[mu] fun p => chi i p • y p := by
    have hLp : MemLp (chi i) ∞ mu := memLp_top_of_bound
      (hChi i).1.continuous.measurable.aestronglyMeasurable 1
      (Eventually.of_forall (hNorm i).1)
    letI : ENNReal.HolderTriple ∞ 2 2 := ⟨by simp⟩
    let SM : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 12)) →L[ℝ] EuclideanSpace ℝ (Fin 12) :=
      ContinuousLinearMap.lsmul ℝ ℝ
    let MY : H →L[ℝ] H := SM.holderL mu ∞ 2 2 (hLp.toLp (chi i))
    refine ⟨MY,?_⟩
    intro y
    filter_upwards [SM.coeFn_holder (r := 2) (hLp.toLp (chi i)) y,hLp.coeFn_toLp]
      with p hMul hScalar
    change SM.holder 2 (hLp.toLp (chi i)) y p = chi i p • y p
    rw [hMul,hScalar]
    rfl
  choose MY hMY using hTarget
  have hNativeTarget (i : Fin q ⊕ Bool) :=
    same_given_linear_frame_cutoff_has_its_literal_native_target_row
      mu (fun p => (targetFrame p).toLinearMap) (fun y p => nativeRead (IY y) p)
      hTargetFrame (chi i) (MY i) (hMY i)
  obtain ⟨_hYSum,hYMapSum⟩ := same_actual_scalar_cutoffs_reconstruct_the_original_source
    mu (ContinuousLinearMap.id ℝ H) (fun _ _ h => h) chi hSquare MY hMY
  let Kcut : Set (Completion.Ambient disk) := closure ((fun p : P => p.val) '' B0)
  let B : Set P := (fun p : P => p.val) ⁻¹' Kcut
  have hKcut : IsCompact Kcut := hCompact0
  have hBClosed : IsClosed B := isClosed_closure.preimage continuous_subtype_val
  have hB : MeasurableSet B := hBClosed.measurableSet
  have hBC : IsCompact (closure ((fun p : P => p.val) '' B)) :=
    hKcut.closure_of_subset (by rintro _ ⟨p,hp,rfl⟩; exact hp)
  have hB0B : B0 ⊆ B := by
    intro p hp
    exact subset_closure ⟨p,hp,rfl⟩
  have hReferenceCore (b : Core) : ∃ y : YT,(jet b,y) ∈
      ASDLinearization.CoreGraph S.bundle S.adjoint S.atlas S.metricData.metric
        mu S.reference S.nativeAdjoint 1 S.weight 0 := by
    obtain ⟨y,hy,_hRows⟩ := regular_source_supplies_actual_reference_rows_with_the_same_two_jets
      S hGeom isR hRegular endRegion hOpen hRegion TY hTY IY targetFrame hTargetFrame b
    exact ⟨y,hy⟩
  have hSharp (i : Fin q ⊕ Bool) : ∃ (Jsharp : X →L[ℝ] H) (Dcut : H →L[ℝ] H),
      IsCompactOperator Jsharp ∧
      (∀ x : X,(fun p => Jsharp x p) =ᵐ[mu] B.indicator (fun p => value x p)) ∧
      Pref.comp (M i) = (MY i).comp Pref+Dcut.comp Jsharp := by
    have hOff (p : P) (hp : p ∉ B) :
        mfderiv (𝓡 4) 𝓘(ℝ,ℝ) (chi i) p = 0 := by
      have h := (hNorm i).2.2.2 p (fun hp0 => hp (hB0B hp0))
      ext v
      apply (NormedSpace.fromTangentSpace (chi i p)).injective
      simpa only [mvfderiv,ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe,ContinuousLinearMap.zero_apply,map_zero]
        using congrArg (fun A => A v) h
    have hDerivative (p : P) (k : Fin 4) :
        ‖mvfderiv (𝓡 4) (chi i) p
          ((CFCMetricReadout.originalMetricONB S.metricData.metric p k).val)‖ ≤ C := by
      have hFrameValue : (CFCMetricReadout.originalMetricONB S.metricData.metric p k).val =
          CovariantSobolev.metricFrame S.metricData.metric p k := by
        let tn := PhysicalTangentMetric.PhysicalTangent.toNative S.metricData.metric p
        change tn (CFCMetricReadout.originalMetricONB S.metricData.metric p k) = _
        rw [congrFun (CFCMetricReadout.originalMetricONB_full_value S.metricData.metric p) k]
        exact tn.apply_symm_apply _
      rw [hFrameValue]
      have h := (pi_norm_le_iff_of_nonneg hC.le).mp ((hNorm i).2.1 p) k
      exact h
    obtain ⟨Jsharp,Dcut,hCompact,hLiteral,hEquation,_hComm⟩ :=
      same_given_native_cutoff_has_one_sharp_physical_commutator
        S hFrame hNu hGeom hWeight hPositive X SX TY IX IY value sourceIndex targetFrame
        hSX hValue hTargetFrame 0 Pref hPref hReferenceCore Kcut hKcut hB
        (chi i) (hChi i).1 (hChi i).2 hOff C hC.le (by
          intro p k
          change ‖mvfderiv (𝓡 4) (chi i) p
            ((CFCMetricReadout.originalMetricONB S.metricData.metric p k).val)‖ ≤ C
          exact hDerivative p k) (M i) (MY i) (hMCore i) (hMY i)
    exact ⟨Jsharp,Dcut,hCompact,hLiteral,hEquation⟩
  choose Jsharp Dcut hJCompact hJLiteral hCommutator using hSharp
  exact ⟨q,V,chi,hV,hCover,hChi,hSquare,hBody,hEnd,hTail,hOrb,hKinds,hEndStart,
    B,M,MY,Dcut,Jsharp,hB,hBC,hM,hNativeZero,hMCore,hMY,hNativeTarget,hMapSum,hYMapSum,
    fun i => ⟨hJCompact i,hJLiteral i,hCommutator i⟩⟩

end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredPRO002ActualRetainedRefinedNativeCutoffs

end -- original noncomputable section
end -- isolated unit
/- END preserved actual finite refinement unit -/
