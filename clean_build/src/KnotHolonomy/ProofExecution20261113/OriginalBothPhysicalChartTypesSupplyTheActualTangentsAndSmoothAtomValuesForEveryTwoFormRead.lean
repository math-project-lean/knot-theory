import KnotHolonomy.ProofExecution20261113.OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
import KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
import KnotHolonomy.ProofExecution20261113.OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle ENNReal NNReal InnerProductSpace
open KnotHolonomy.ProofExecution20261113
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (bracket matrixRead)
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm

open OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
open OriginalNativeCompactInteriorHolonomyEnergy (Atom)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open PhysicalTangentMetric PhysicalTangent
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 431000000
set_option maxRecDepth 110000
set_option synthInstance.maxHeartbeats 3600000

namespace KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead

universe u

private theorem two_slot_expansion
    (A : MultilinearMap ℝ (fun _ : Fin 2 => Model 4) ℝ)
    (b v : Fin 4 → Model 4) (c : Fin 4 → Fin 4 → ℝ)
    (hv : ∀ i, v i = ∑ j : Fin 4, c i j • b j)
    (k l : Fin 4) :
    A ![v k, v l] =
      ∑ w : Fin 2 → Fin 4,
        (c k (w 0) * c l (w 1)) * A (fun t => b (w t)) := by
  let I : Fin 2 → Fin 4 := ![k,l]
  have hargs (t : Fin 2) :
      (![v k,v l] : Fin 2 → Model 4) t =
        ∑ j : Fin 4, c (I t) j • b j := by
    fin_cases t
    · exact hv k
    · exact hv l
  rw [funext hargs, A.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [A.map_smul_univ, Fin.prod_univ_two, smul_eq_mul]
  rfl

private theorem smooth_coordinate_derivative
    (F : OpenPartialHomeomorph (Model 4) (Model 4))
    (hF : ContDiffOn ℝ ∞ F F.source)
    (e : Model 4) (j : Fin 4) :
    ContDiffOn ℝ ∞
      (fun z => (fderiv ℝ (fun w => F w) z e).ofLp j) F.source := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w => F w)) F.source :=
    hF.fderiv_of_isOpen F.open_source (by simp)
  have he : ContDiffOn ℝ ∞
      (fun z => fderiv ℝ (fun w => F w) z e) F.source :=
    hd.clm_apply contDiffOn_const
  exact (contDiffOn_piLp 2).1 he j

private theorem ordinary_pair
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (Z : Atom S) (a : P) (k l : Fin 4),
      let χ := extChartAt (𝓡 4) a
      ContDiffOn ℝ ∞ (fun z =>
        Z.η (χ.symm z) ![chartFrame a z k, chartFrame a z l]) χ.target := by
  intro G
  let _ := G.ambientCharts
  intro P Z a k l χ
  have h := Z.smoothη a ![k,l]
  refine h.congr ?_
  intro z _
  apply congrArg (Z.η (χ.symm z))
  funext t
  fin_cases t <;> rfl

private theorem smooth_weighted_frame
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) :
    let G := S.completion
    letI := G.ambientCharts
    let P := ASDGeometry.Complement G
    ∀ (Z : Atom S) (a : P) (X : Set (Model 4))
      (β : Model 4 → Model 4) (ρ : Model 4 → P)
      (v : Model 4 → Fin 4 → Model 4)
      (c : Model 4 → Fin 4 → Fin 4 → ℝ) (k l : Fin 4),
      let χ := extChartAt (𝓡 4) a
      ContDiffOn ℝ ∞ β X →
      MapsTo β X χ.target →
      (∀ z ∈ X, χ.symm (β z) = ρ z) →
      (∀ i j, ContDiffOn ℝ ∞ (fun z => c z i j) X) →
      (∀ z ∈ X, ∀ i, v z i =
        ∑ j : Fin 4, c z i j • (chartFrame a (β z) j : Model 4)) →
      ContDiffOn ℝ ∞ (fun z => Z.η (ρ z) ![v z k, v z l]) X := by
  intro G
  let _ := G.ambientCharts
  intro P Z a X β ρ v c k l χ hβ hm hp hc hv
  let f := fun (w : Fin 2 → Fin 4) (z : Model 4) =>
    Z.η (χ.symm (β z)) (fun t => chartFrame a (β z) (w t))
  have hf (w : Fin 2 → Fin 4) : ContDiffOn ℝ ∞ (f w) X :=
    (Z.smoothη a w).comp hβ hm
  have hs : ContDiffOn ℝ ∞ (fun z =>
      ∑ w : Fin 2 → Fin 4,
        (c z k (w 0) * c z l (w 1)) * f w z) X := by
    apply ContDiffOn.sum
    intro w _
    exact ((hc k (w 0)).mul (hc l (w 1))).mul (hf w)
  refine hs.congr ?_
  intro z hz
  let A : MultilinearMap ℝ (fun _ : Fin 2 => Model 4) ℝ :=
    (Z.η (χ.symm (β z))).toContinuousMultilinearMap.toMultilinearMap
  let b := fun j => (chartFrame a (β z) j : Model 4)
  have he : Z.η (ρ z) ![v z k,v z l] = A ![v z k,v z l] :=
    congrArg (fun q : P => Z.η q ![v z k,v z l]) (hp z hz).symm
  exact he.trans (two_slot_expansion A b (v z) (c z) (hv z hz) k l)

theorem each_actual_chart_pair_is_one_smooth_scalar_form_reading_and_uses_the_same_tangents_as_the_original_two_form :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let ctr := fun i : I => Sum.elim (fun a : P => χ a a)
      (fun s => (C s).chart.chart.symm (Completion.surfaceMap disk s)) i
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    ∀ (i : I) (α : Model 4 → Model 4) (ρ : Model 4 → P)
      (X : Set (Model 4)) (y : Model 4),
      IsOpen X → y ∈ X → ContDiffOn ℝ ∞ α X → MapsTo α X (valid i) →
      (∀ z ∈ X, proj i (α z) = (ρ z).val) →
      ∃ (Ω : Set (Model 4)) (v : ∀ z, Fin 4 → TangentSpace (𝓡 4) (ρ z)),
        IsOpen Ω ∧ y ∈ Ω ∧ Ω ⊆ X ∧
        (∀ (Z : Atom S) (k l : Fin 4),
          ContDiffOn ℝ ∞ (fun z => Z.η (ρ z) ![v z k, v z l]) Ω) ∧
        ∀ z ∈ Ω, ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4),
          ∃ γ : ASDAdjoint.Section E,
            γ (ρ z) = Y (ρ z) ![v z k, v z l] ∧ obs i γ (α z) = read i Y (α z) k l := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T ctr proj obs read valid i α ρ X y hX hy hα hm hp
  cases i with
  | inl a =>
    have hpoint (z : Model 4) (hz : z ∈ X) :
        (χ a).symm (α z) = ρ z :=
      Subtype.ext (hp z hz)
    let v : Model 4 → Fin 4 → Model 4 :=
      fun z j => chartFrame a (α z) j
    refine ⟨X, v, hX, hy, Set.Subset.rfl, ?_, ?_⟩
    · intro Z k l
      have htarget : MapsTo α X (χ a).target := hm
      have hs := (ordinary_pair S Z a k l).comp hα htarget
      refine hs.congr ?_
      intro z hz
      exact congrArg (fun q : P => Z.η q ![v z k,v z l]) (hpoint z hz).symm
    · intro z hz Y k l
      let q := (χ a).symm (α z)
      let t := Y q ![v z k,v z l]
      let γ : ASDAdjoint.Section E :=
        Function.update (fun p => (0 : ASDAdjoint.Fiber E p)) q t
      have hγ : γ q = t := Function.update_self _ _ _
      refine ⟨γ, ?_, ?_⟩
      · have hval : ∀ p : P, q = p → γ p = Y p ![v z k,v z l] := by
          intro p he
          subst p
          exact hγ
        exact hval (ρ z) (hpoint z hz)
      · exact congrArg ((T a).continuousLinearMapAt ℝ q) hγ
  | inr s =>
    let D := atCover S s
    let p := ASDAdjoint.coverPoint ν (C s).chart
    let e := S4StereographicMetric.basis
    have hD (z : Model 4) (hz : z ∈ X) : α z ∈ D := by
      refine ⟨hm hz, ?_⟩
      have he : ASDGeometry.uniformizingMap G ν (C s).chart (α z) =
          (ρ z).val := hp z hz
      rw [he]
      exact (ρ z).property
    have hpoint (z : Model 4) (hz : z ∈ X) :
        p ⟨α z,hD z hz⟩ = ρ z :=
      Subtype.ext (hp z hz)
    let a := ρ y
    let w₀ : ↥D := ⟨α y,hD y hy⟩
    have hcenter : p w₀ ∈ (χ a).source := by
      have he : p w₀ = a := hpoint y hy
      rw [he]
      exact mem_extChartAt_source a
    have hchange :=
      (the_same_fixed_ordinary_target_admits_both_the_original_ordinary_and_the_off_axis_physical_changes
        S a Set.univ isOpen_univ).2
    obtain ⟨F, h₀, _, ht, hF, _, hrows⟩ :=
      hchange s Set.univ w₀ isOpen_univ (Set.mem_univ _) hcenter (Set.mem_univ _)
    let Ω := X ∩ α ⁻¹' F.source
    have hopen : IsOpen Ω :=
      hα.continuousOn.isOpen_inter_preimage hX F.open_source
    have hsub : Ω ⊆ X := fun _ hz => hz.1
    have hsrc : MapsTo α Ω F.source := fun _ hz => hz.2
    let β := fun z => F (α z)
    have hβ : ContDiffOn ℝ ∞ β Ω :=
      hF.comp (hα.mono hsub) hsrc
    have htgt : MapsTo β Ω (χ a).target := by
      intro z hz
      exact (ht (F.map_source (hsrc hz))).1
    have hbase (z : Model 4) (hz : z ∈ Ω) :
        (χ a).symm (β z) = ρ z := by
      let w : ↥D := ⟨α z,hD z hz.1⟩
      exact (hrows w hz.2).1.trans (hpoint z hz.1)
    let c := fun (z : Model 4) (i j : Fin 4) =>
      (fderiv ℝ (fun x => F x) (α z) (e i)).ofLp j
    have hc (i j : Fin 4) : ContDiffOn ℝ ∞ (fun z => c z i j) Ω :=
      (smooth_coordinate_derivative F hF (e i) j).comp (hα.mono hsub) hsrc
    let v : Model 4 → Fin 4 → Model 4 := fun z i =>
      ∑ j : Fin 4, c z i j • (chartFrame a (β z) j : Model 4)
    refine ⟨Ω, v, hopen, ⟨hy,h₀⟩, hsub, ?_, ?_⟩
    · intro Z k l
      exact smooth_weighted_frame S Z a Ω β ρ v c k l hβ htgt hbase hc
        (fun _ _ _ => rfl)
    · intro z hz Y k l
      have hd : α z ∈ atCover S s := hD z hz.1
      let w : ↥D := ⟨α z,hd⟩
      let q := p w
      let u : Fin 4 → Model 4 :=
        fun i => ASDAdjoint.coverTangent ν (C s).chart w (e i)
      have hu (i : Fin 4) : u i = v z i :=
        (hrows w hz.2).2.2 i
      let t := Y q ![u k,u l]
      let γ : ASDAdjoint.Section E :=
        Function.update (fun x => (0 : ASDAdjoint.Fiber E x)) q t
      have hγ : γ q = t := Function.update_self _ _ _
      refine ⟨γ, ?_, ?_⟩
      · have hval : ∀ x : P, q = x → γ x = Y x ![v z k,v z l] := by
          intro x he
          subst x
          rw [← hu k, ← hu l]
          exact hγ
        exact hval (ρ z) (hpoint z hz.1)
      · dsimp only [obs, read, Sum.elim]
        rw [dite_eq_left hd, dite_eq_left hd]
        exact congrArg ((C s).fiberIsometry w) hγ

end KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead
