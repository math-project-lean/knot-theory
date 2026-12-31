import KnotHolonomy.ProofExecution20261113.OriginalRegularWindowsReadEveryOrdinaryTargetAndItsActualPhysicalTangent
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
open KnotHolonomy.Analysis.SU2BoundaryPlane (SU2)
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)
open PhysicalTangentMetric PhysicalTangent
open scoped Matrix Matrix.Norms.Elementwise Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 431000000
set_option maxRecDepth 110000
set_option synthInstance.maxHeartbeats 3600000
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd)
set_option maxRecDepth 125000
set_option synthInstance.maxHeartbeats 4700000
set_option synthInstance.maxSize 5200

namespace KnotHolonomy.ProofExecution20261113.OriginalBothActualFrameObservationsOfTheSameTwoFormAgreeThroughTheFullJacobianOnEveryPhysicalOverlap

universe u

private theorem expand_pair {U : Type*} [AddCommGroup U] [Module ℝ U]
    (A : MultilinearMap ℝ (fun _ : Fin 2 => Model 4) U)
    (b : Fin 4 → Model 4) (c d : Fin 4 → ℝ) :
    A ![∑ a, c a • b a, ∑ a, d a • b a] =
      ∑ a, ∑ t, (c a * d t) • A ![b a,b t] := by
  let σ : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun w => (w 0,w 1)
      invFun := fun p => ![p.1,p.2]
      left_inv := by intro w; funext i; fin_cases i <;> rfl
      right_inv := by intro p; rfl }
  let f := fun p : Fin 4 × Fin 4 => (c p.1 * d p.2) • A ![b p.1,b p.2]
  have he : (![∑ a, c a • b a, ∑ a, d a • b a] : Fin 2 → Model 4) =
      fun i => ∑ a, (![c,d] i a) • b a := by
    funext i
    fin_cases i <;> rfl
  rw [he, A.map_sum]
  refine Eq.trans (b := ∑ p, f p) ?_ (Fintype.sum_prod_type f)
  apply Fintype.sum_equiv σ
  intro w
  rw [A.map_smul_univ, Fin.prod_univ_two]
  have h : (fun i => b (w i)) = ![b (w 0), b (w 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
  rfl

private theorem change_rows
    (A B R : Model 4 → Model 4) (y : Model 4)
    (hA : A =ᶠ[𝓝 y] B ∘ R)
    (hB : DifferentiableAt ℝ B (R y)) (hR : DifferentiableAt ℝ R y)
    (b : Fin 4 → Model 4) (k : Fin 4) :
    let e := S4StereographicMetric.basis
    (∑ t : Fin 4, (fderiv ℝ A y (e k)).ofLp t • b t) =
      ∑ a : Fin 4, (fderiv ℝ R y (e k)).ofLp a •
        ∑ t : Fin 4, (fderiv ℝ B (R y) (e a)).ofLp t • b t := by
  intro e
  let w := fderiv ℝ R y (e k)
  have hs : ∑ j : Fin 4, w.ofLp j • e j = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      S4StereographicMetric.basis, e] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  have hD : fderiv ℝ A y (e k) =
      ∑ j : Fin 4, w.ofLp j • fderiv ℝ B (R y) (e j) := by
    rw [hA.fderiv_eq, fderiv_comp y hB hR, ContinuousLinearMap.comp_apply]
    exact (congrArg (fderiv ℝ B (R y)) hs.symm).trans (by simp only [map_sum, map_smul])
  rw [hD]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm


theorem the_same_actual_gauged_two_form_uses_the_two_true_tangent_slots_and_the_same_adjoint_action_even_at_the_axis :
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
    ∀ (i j : I) (F : OpenPartialHomeomorph (Model 4) (Model 4))
      (y : Model 4) (τ : V ≃ₗᵢ[ℝ] V),
    let z := F.symm y
    let e := S4StereographicMetric.basis
    let P := fun (k a : Fin 4) => (fderiv ℝ (fun w => F.symm w) y (e k)).ofLp a
    ContDiffOn ℝ ∞ F.symm F.target →
    y ∈ F.target → y ∈ valid j → z ∈ valid i →
    (∀ w ∈ F.source, proj i w = proj j (F w)) →
    (∀ γ, obs i γ z = τ (obs j γ y)) →
    ∀ (g h : SU2), (∀ v, actualAd g (τ v) = τ (actualAd h v)) →
    ∀ (Y : ASDClosedGraph.TwoForm E) (k l : Fin 4),
      actualAd h (read j Y y k l) =
        ∑ a : Fin 4, ∑ b : Fin 4,
          (P k a * P l b) • τ.symm (actualAd g (read i Y z a b)) := by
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
  intro I C χ T ctr proj obs read valid i j F y τ z e D hF hy hj hi hproj hτ g h had Y k l
  have hp : proj i z = proj j y :=
    (hproj z (F.map_target hy)).trans (congrArg (proj j) (F.right_inv hy))
  by_cases hpoint : ∃ p : P, proj j y = p.val
  case neg =>
    have hz (m : I) (x : Model 4) (hx : proj m x = proj j y) (a t : Fin 4) :
        read m Y x a t = 0 := by
      cases m with
      | inl b => exact (hpoint ⟨(χ b).symm x,hx.symm⟩).elim
      | inr s =>
        have hn : x ∉ atCover S s := fun hx' =>
          hpoint ⟨ASDAdjoint.coverPoint ν (C s).chart ⟨x,hx'⟩,hx.symm⟩
        dsimp only [read, Sum.elim]
        rw [dite_eq_right hn]
    simp only [hz j y rfl, hz i z hp, map_zero, smul_zero, Finset.sum_const_zero]
  obtain ⟨p,hp'⟩ := hpoint
  let γ := fun (u v : Model 4) (q : P) => Y q ![u,v]
  let row := fun (A : OpenPartialHomeomorph (Model 4) (Model 4)) (x : Model 4)
      (r : Fin 4) => ∑ t : Fin 4, (fderiv ℝ (fun w => A w) x (e r)).ofLp t •
        (chartFrame p (A x) t : Model 4)
  have branch (m : I) (x : Model 4) (hx : x ∈ valid m) (he : proj m x = p.val) :
      ∃ A : OpenPartialHomeomorph (Model 4) (Model 4), x ∈ A.source ∧
        ContDiffOn ℝ ∞ A A.source ∧
        (∀ w ∈ A.source, ∃ q : P, proj m w = q.val ∧ A w = χ p q) ∧
        ∀ a t, read m Y x a t = obs m (γ (row A x a) (row A x t)) x := by
    let U := Metric.ball (ctr (.inl p)) 1
    have hmem (q : P) (heq : q = p) : χ p q ∈ U := by
      rw [heq]
      exact Metric.mem_ball_self zero_lt_one
    have hchange :=
      the_same_fixed_ordinary_target_admits_both_the_original_ordinary_and_the_off_axis_physical_changes
        S p U Metric.isOpen_ball
    cases m with
    | inl b =>
      have hq : (χ b).symm x = p := Subtype.ext he
      have hs : (χ b).symm x ∈ (χ p).source := by
        rw [hq]
        exact mem_extChartAt_source p
      obtain ⟨A, ha, _, _, hc, _, hr⟩ :=
        hchange.1 b Set.univ x isOpen_univ (mem_univ _) hx hs (hmem _ hq)
      refine ⟨A,ha,hc,fun w hw => ⟨(χ b).symm w,rfl,(hr w hw).2.1⟩,?_⟩
      intro a t
      have hv (r : Fin 4) : (chartFrame b x r : Model 4) = row A x r :=
        (hr x ha).2.2 r
      rw [← hv a, ← hv t]
      rfl
    | inr s =>
      let q := ASDAdjoint.coverPoint ν (C s).chart
      have hd : x ∈ atCover S s := by
        refine ⟨hx,?_⟩
        have hval : ASDGeometry.uniformizingMap G ν (C s).chart x = p.val := he
        rw [hval]
        exact p.property
      let u : ↥(atCover S s) := ⟨x,hd⟩
      have hs : q u ∈ (χ p).source := by
        have hq : q u = p := Subtype.ext he
        rw [hq]
        exact mem_extChartAt_source p
      obtain ⟨A, ha, hsub, _, hc, _, hr⟩ :=
        hchange.2 s Set.univ u isOpen_univ (mem_univ _) hs (hmem (q u) (Subtype.ext he))
      refine ⟨A,ha,hc,?_,?_⟩
      · intro w hw
        let v : ↥(atCover S s) := ⟨w,(hsub hw).1⟩
        exact ⟨q v,rfl,(hr v hw).2.1⟩
      · intro a t
        have hv (r : Fin 4) :
            (ASDAdjoint.coverTangent ν (C s).chart u (e r) : Model 4) = row A x r :=
          (hr u ha).2.2 r
        rw [← hv a, ← hv t]
        dsimp only [read,obs,Sum.elim]
        rw [dite_eq_left hd,dite_eq_left hd]
        rfl
  obtain ⟨A,hA,_,hqa,ra⟩ := branch j y hj hp'
  obtain ⟨B,hB,hc,hqb,rb⟩ := branch i z hi (hp.trans hp')
  have hgerm : (fun w => A w) =ᶠ[𝓝 y] (fun w => B w) ∘ (fun w => F.symm w) := by
    have ht : Tendsto F.symm (𝓝 y) (𝓝 z) := F.symm.continuousAt hy
    filter_upwards [A.open_source.mem_nhds hA,ht (B.open_source.mem_nhds hB),
      F.open_target.mem_nhds hy] with w hw hw' hwF
    obtain ⟨q,hq,ha⟩ := hqa w hw
    obtain ⟨q',hq',hb⟩ := hqb (F.symm w) hw'
    have hqq : q' = q := Subtype.ext (hq'.symm.trans
      ((hproj _ (F.map_target hwF)).trans ((congrArg (proj j) (F.right_inv hwF)).trans hq)))
    exact ha.trans ((congrArg (χ p) hqq.symm).trans hb.symm)
  have hrows (r : Fin 4) : row A y r = ∑ a : Fin 4, D r a • row B z a := by
    let b := fun t => (chartFrame p (B z) t : Model 4)
    have he : A y = B z := hgerm.eq_of_nhds
    dsimp only [row]
    rw [he]
    exact change_rows _ _ _ y hgerm
      ((hc.contDiffAt (B.open_source.mem_nhds hB)).differentiableAt (by simp))
      ((hF.contDiffAt (F.open_target.mem_nhds hy)).differentiableAt (by simp)) b r
  have hex (m : I) (x : Model 4) (b : Fin 4 → Model 4) :
      obs m (γ (∑ a, D k a • b a) (∑ t, D l t • b t)) x =
        ∑ a, ∑ t, (D k a * D l t) • obs m (γ (b a) (b t)) x := by
    have hval (q : P) :
        γ (∑ a, D k a • b a) (∑ t, D l t • b t) q =
          ∑ a, ∑ t, (D k a * D l t) • γ (b a) (b t) q :=
      expand_pair (Y q).toContinuousMultilinearMap.toMultilinearMap b (D k) (D l)
    cases m with
    | inl a =>
      dsimp only [obs,Sum.elim]
      rw [hval]
      simp only [map_sum,map_smul]
    | inr s =>
      dsimp only [obs,Sum.elim]
      by_cases hd : x ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart
      · simp only [dite_eq_left hd]
        rw [hval]
        simp only [map_sum,map_smul]
      · simp only [dite_eq_right hd,smul_zero,Finset.sum_const_zero]
  have hact (v : V) : actualAd h v = τ.symm (actualAd g (τ v)) := by
    rw [had, τ.symm_apply_apply]
  rw [ra, hact, ← hτ, hrows k, hrows l, hex]
  simp only [map_sum,map_smul,rb]

end KnotHolonomy.ProofExecution20261113.OriginalBothActualFrameObservationsOfTheSameTwoFormAgreeThroughTheFullJacobianOnEveryPhysicalOverlap
