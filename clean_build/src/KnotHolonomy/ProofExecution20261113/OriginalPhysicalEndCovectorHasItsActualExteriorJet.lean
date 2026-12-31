import KnotHolonomy.ProofExecution20261113.OriginalEndGraphPrimitiveRecoversItsPhysicalCurl
import KnotHolonomy.ProofExecution20261113.FirstCovariantTensor
import KnotHolonomy.ProofExecution20261113.ChartLeviCivita
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Tactic.FinCases

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 16000000

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement KnotHolonomy.Family.KnotTubeMap
open KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.ProofExecution20261113
open OriginalEndGraphPrimitiveRecoversItsPhysicalCurl (Core tensor valueRead jetRead)

open FirstCovariantTensor TrivialTensorChartSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCovectorHasItsActualExteriorJet

private theorem coordinate_smooth {K : Representative} :
    ∀ (q : Complement K) (u : Model 3),
      ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
        (fun y => (⟨y, nativeChartCoordinateField (𝓡 3) q u y⟩ :
          TangentBundle (𝓡 3) (Complement K))) q := by
  intro q u
  have hu : ContMDiffAt 𝓘(ℝ, Model 3) 𝓘(ℝ, Model 3).tangent ∞
      (fun z : Model 3 => (⟨z, (NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm u⟩ :
        TangentBundle 𝓘(ℝ, Model 3) (Model 3))) (extChartAt (𝓡 3) q q) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact hu.mpullback_vectorField_preimage
    (contMDiffAt_extChartAt' (n := ∞) (mem_chart_source (Model 3) q))
    (isInvertible_mfderiv_extChartAt (mem_extChartAt_source q)) (by simp)

private theorem coordinate_read {K : Representative} :
    ∀ (q : Complement K) (u z : Model 3),
      z ∈ (extChartAt (𝓡 3) q).target →
      chartVector q (nativeChartCoordinateField (𝓡 3) q u) z = u := by
  intro q u z hz
  have h := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 3) hz
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ] at h
  have hvalue := DFunLike.congr_fun h u
  unfold chartVector
  dsimp only
  rw [nativeChartCoordinateField_inverseChart (𝓡 3) q u hz]
  exact hvalue

private theorem first_chart_row {K : Representative}
    (g : SmoothMetric (n := 3) (Complement K))
    (T : Tensor (n := 3) (V := Bundle.Trivial (Complement K) ℝ) 1)
    (hT : SmoothTensor ℝ T) (q : Complement K) :
    let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ
    let c := extChartAt (𝓡 3) q
    let x := c q
    let U (z : Model 3) (i : Fin 3) := T (c.symm z) ![chartFrame q z i]
    ∀ l i : Fin 3,
      firstTensor ℝ g D T hT q ![chartFrame q x l, chartFrame q x i] =
        fderiv ℝ (fun z => U z i) x (EuclideanSpace.basisFun (Fin 3) ℝ l) -
          ∑ k, christoffel g q x k l i • U x k := by
  classical
  intro D c x U l i
  let P := Complement K
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let X (i : Fin 3) : VectorField (n := 3) (M := P) := nativeChartCoordinateField (𝓡 3) q (b i)
  have hq : q ∈ c.source := mem_extChartAt_source q
  have hx : x ∈ c.target := c.map_source hq
  have hBack : c.symm x = q := c.left_inv hq
  have hXChart (k : Fin 3) (z : Model 3) (hz : z ∈ c.target) :
      X k (c.symm z) = chartFrame q z k :=
    nativeChartCoordinateField_inverseChart (𝓡 3) q (b k) hz
  have hXCenter (k : Fin 3) : X k q = chartFrame q x k :=
    (congrArg (fun p => (X k p : Model 3)) hBack).symm.trans (hXChart k x hx)
  have hXRead (k : Fin 3) :
      chartVector q (X k) =ᶠ[𝓝 x] fun _ => b k := by
    filter_upwards [(isOpen_extChartAt_target q).mem_nhds hx] with z hz
    exact coordinate_read q (b k) z hz
  let Γ : Fin 3 → Fin 3 → ℝ := fun k s => christoffel g q x k l s
  have hLC (k : Fin 3) : leviCivitaFormula g (X k) (X l) q =
      ∑ t : Fin 3, Γ t k • chartFrame q x t := by
    have hDeriv : fderiv ℝ (chartVector q (X k)) x = 0 := by
      rw [(hXRead k).fderiv_eq, fderiv_const_apply]
    have hBasis (r s : Fin 3) : (b r) s = if s = r then 1 else 0 := by
      simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    change (∑ o : Fin 3, (((fderiv ℝ (chartVector q (X k)) x)
          (chartVector q (X l) x)) o +
        ∑ s : Fin 3, ∑ t : Fin 3, christoffel g q x o s t *
          (chartVector q (X l) x) s * (chartVector q (X k) x) t) • chartFrame q x o) = _
    simp only [hDeriv, (hXRead l).eq_of_nhds, (hXRead k).eq_of_nhds,
      zero_apply, PiLp.zero_apply, zero_add, hBasis, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Γ]
  let σ (p : P) : ℝ := T p ![X i p]
  have hLocalTuple (p : P) :
      (fun t : Fin 1 => X ((![i] : Fin 1 → Fin 3) t) p) = ![X i p] := by
    funext t
    fin_cases t; rfl
  have hσSmooth : ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ σ q := by
    have h := (contMDiffAt_trivial_section_iff (𝓡 3) ℝ _ _).mp
      (chartComponent_smoothAt ℝ T hT q (![i] : Fin 1 → Fin 3))
    change ContMDiffAt (𝓡 3) 𝓘(ℝ,ℝ) ∞ (fun p => T p (fun t => X (![i] t) p)) q at h
    simpa only [hLocalTuple, σ] using h
  have hσDerivative :
      mvfderiv (𝓡 3) σ q (X l q) = fderiv ℝ (fun z => U z i) x (b l) := by
    have hScalar := chartScalar_directional q σ (hσSmooth.mdifferentiableAt (by simp)) (X l)
    have hNear : (fun z => σ (c.symm z)) =ᶠ[𝓝 x] fun z => U z i := by
      filter_upwards [(isOpen_extChartAt_target q).mem_nhds hx] with z hz
      change T (c.symm z) ![X i (c.symm z)] =
        T (c.symm z) ![chartFrame q z i]
      rw [hXChart i z hz]
    change (fderiv ℝ (fun z => σ (c.symm z)) x) (chartVector q (X l) x) = _ at hScalar
    rw [hNear.fderiv_eq, (hXRead l).eq_of_nhds] at hScalar
    calc
      mvfderiv (𝓡 3) σ q (X l q) =
          ((mfderiv (𝓡 3) 𝓘(ℝ,ℝ) σ q) (X l q) : ℝ) := rfl
      _ = _ := hScalar.symm
  let Y : Fin 2 → VectorField (n := 3) (M := P) := ![X l, X i]
  have hY (k : Fin 2) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
      (fun p => (⟨p, Y k p⟩ : TangentBundle (𝓡 3) P)) q := by
    fin_cases k
    · exact coordinate_smooth q (b l)
    · exact coordinate_smooth q (b i)
  have hStep := covariantStep_eq_firstTensor ℝ g D T hT q Y hY
  have hYValue : (fun k => Y k q) = ![chartFrame q x l, chartFrame q x i] := by
    funext k
    fin_cases k
    · exact hXCenter l
    · exact hXCenter i
  rw [hYValue] at hStep
  let t : Fin 1 → VectorField (n := 3) (M := P) := fun k => Y k.succ
  let Lc := leviCivitaFormula g (X i) (X l)
  have hTail (p : P) : (fun k => t k p) = ![X i p] := by
    funext k
    fin_cases k; rfl
  have hUpdated : (fun k => Function.update t 0 Lc k q) = ![Lc q] := by
    funext k
    fin_cases k; simp [t, Y]
  have hStepValue : covariantStep ℝ g D 1 (fun Y p => T p (fun k => Y k p)) Y q =
      mvfderiv (𝓡 3) σ q (X l q) - T q ![Lc q] := by
    change D (fun p => T p (fun k => t k p)) q (X l q) -
      (∑ r : Fin 1, T q (fun k => Function.update t r (leviCivitaFormula g (t r) (Y 0)) k q)) = _
    rw [Fin.sum_univ_one]
    change D (fun p => T p (fun k => t k p)) q (X l q) -
      T q (fun k => Function.update t 0 Lc k q) = _
    simp only [hTail, hUpdated]
    rfl
  have hAtCenter (s : Fin 3) : T q ![chartFrame q x s] = U x s :=
    (congrArg (fun p : P => T p ![chartFrame q x s]) hBack).symm
  let R := (T q).toContinuousLinearMap ![0] (0 : Fin 1)
  have hR (w : TangentSpace (𝓡 3) q) : R w = T q ![w] := by
    change T q (Function.update ![0] 0 w) = _
    apply congrArg (T q)
    funext k
    fin_cases k; simp
  have hLower : T q ![Lc q] = ∑ k : Fin 3, Γ k i • U x k := by
    calc
      _ = R (Lc q) := (hR _).symm
      _ = R (∑ k : Fin 3, Γ k i • chartFrame q x k) := congrArg R (hLC i)
      _ = ∑ k : Fin 3, R (Γ k i • chartFrame q x k) := map_sum R _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro k _
        exact (map_smul R _ _).trans (congrArg (Γ k i • ·) ((hR _).trans (hAtCenter k)))
  rw [← hStep, hStepValue, hσDerivative, hLower]

private theorem smooth_of_basis
    (L : Model 3 → Model 3 →L[ℝ] ℝ) (U : Set (Model 3))
    (h : ∀ i : Fin 3, ContDiffOn ℝ ∞
      (fun z => L z (EuclideanSpace.basisFun (Fin 3) ℝ i)) U) :
    ContDiffOn ℝ ∞ L U := by
  classical
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let H := Model 3 →L[ℝ] ℝ
  let read : H →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun B i => B (b i)
      map_add' := by intro B C; rfl
      map_smul' := by intro r B; rfl }
  have hinj : Function.Injective read := by
    intro B C hBC
    have heq : B.toLinearMap = C.toLinearMap := by
      apply b.toBasis.ext
      intro i
      exact congrFun hBC i
    exact ContinuousLinearMap.ext fun v => DFunLike.congr_fun heq v
  obtain ⟨R,hR⟩ := read.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let F := R.toContinuousLinearMap
  have hread : ContDiffOn ℝ ∞ (fun z => read (L z)) U :=
    contDiffOn_pi.mpr h
  apply (F.contDiff.comp_contDiffOn hread).congr
  intro z _
  exact (DFunLike.congr_fun hR (L z)).symm

private theorem exterior_pair
    {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : V → V [⋀^Fin 1]→L[ℝ] F} {x : V}
    (hA : DifferentiableAt ℝ A x) (u v : V) :
    extDeriv A x ![u,v] =
      fderiv ℝ (fun y => A y ![v]) x u - fderiv ℝ (fun y => A y ![u]) x v := by
  let t : Fin 2 → V := ![u,v]
  have h0 : (0 : Fin 2).removeNth t = ![v] := by
    funext i
    fin_cases i; rfl
  have h1 : (1 : Fin 2).removeNth t = ![u] := by
    funext i
    fin_cases i; rfl
  change extDeriv A x t = _
  rw [extDeriv_apply hA, Fin.sum_univ_two, h0, h1]
  norm_num [t, sub_eq_add_neg]

private theorem skew_from_basis
    (B : Model 3 [⋀^Fin 2]→L[ℝ] ℝ) (J : Model 3 [×2]→L[ℝ] ℝ)
    (L : Model 3 →L[ℝ] Model 3)
    (h : ∀ i j : Fin 3,
      let b := EuclideanSpace.basisFun (Fin 3) ℝ
      B ![b i,b j] = J ![L (b i),L (b j)] - J ![L (b j),L (b i)]) :
    ∀ u v : Model 3, B ![u,v] = J ![L u,L v] - J ![L v,L u] := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let R : Model 3 [×2]→L[ℝ] ℝ := J.compContinuousLinearMap (fun _ => L)
  let p : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  let C : Model 3 [×2]→L[ℝ] ℝ := R - R.domDomCongr p
  have hR (u v : Model 3) : R ![u,v] = J ![L u,L v] := by
    change J (fun i => L (![u,v] i)) = _
    apply congrArg J
    funext i
    fin_cases i <;> rfl
  have hC (u v : Model 3) : C ![u,v] = J ![L u,L v] - J ![L v,L u] := by
    let t : Fin 2 → Model 3 := ![u,v]
    have hs : t ∘ p = ![v,u] := by
      funext i
      fin_cases i <;> rfl
    change R ![u,v] - R (t ∘ p) = _
    rw [hs, hR, hR]
  have heq : B.toContinuousMultilinearMap = C := by
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin 2 => b.toBasis)
    intro a
    change B (fun i => b (a i)) = C (fun i => b (a i))
    have ht : (fun i : Fin 2 => b (a i)) = ![b (a 0),b (a 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [ht, hC]
    exact h (a 0) (a 1)
  intro u v
  change B.toContinuousMultilinearMap ![u,v] = _
  rw [heq, hC]

theorem physical_end_covector_has_its_actual_exterior_jet :
  ∀ (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (a : Core K ν hn) (q : Complement K),
  let e := extChartAt (𝓡 3) q;
  let x := e q;
  let E : ∀ z : Model 3, Model 3 →L[ℝ] TangentSpace (𝓡 3) (e.symm z) :=
    fun z => mfderivWithin (𝓡 3) (𝓡 3) e.symm e.target z;
  let L := fun z => (a.val (e.symm z)).comp (E z);
  let A := fun z => ContinuousAlternatingMap.ofSubsingleton ℝ (Model 3) ℝ (0 : Fin 1) (L z);
  let c := chartAt (Model 3) q;
  let f : TangentSpace (𝓡 3) q → Model 3 := fun v => mfderiv (𝓡 3) (𝓡 3) c q v;
  let g := BoundaryConeMetric.metric K (ν : ℝ) hn;
  let D := trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ;
  let J := jetAt ℝ g D (tensor a.val) 1 q;
  let r := patchedConeFrame K (ν : ℝ) 1 q;
  let R := jetRead K ν hn a.val q;
  ContDiffOn ℝ ∞ L e.target ∧
  ContDiffOn ℝ ∞ A e.target ∧
  ContDiffAt ℝ ∞ A x ∧
  (∀ z v, A z ![v] = a.val (e.symm z) (E z v)) ∧
  (∀ v, A x ![f v] = a.val q v) ∧
  (∀ u v : Model 3, extDeriv A x ![u,v] =
    J ![E x u,E x v] - J ![E x v,E x u]) ∧
  (∀ u v : TangentSpace (𝓡 3) q, extDeriv A x ![f u,f v] =
    J ![u,v] - J ![v,u]) ∧
  (∀ i : Fin 3, A x ![f (r i)] = valueRead K ν a.val q i) ∧
  ∀ i j : Fin 3, extDeriv A x ![f (r i),f (r j)] = R (i,j) - R (j,i) := by
  classical
  intro K ν hn a q e x E L A c f g D J r R
  let T := tensor a.val
  have hT : SmoothTensor ℝ T := a.property.1
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let U (z : Model 3) (i : Fin 3) := T (e.symm z) ![chartFrame q z i]
  have hq : q ∈ e.source := mem_extChartAt_source q
  have hx : x ∈ e.target := e.map_source hq
  have hopen : IsOpen e.target := isOpen_extChartAt_target q
  have hframe (z : Model 3) (hz : z ∈ e.target) (i : Fin 3) :
      E z (b i) = chartFrame q z i := by
    dsimp only [E]
    rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds hz)]
    rfl
  have hread (i : Fin 3) (z : Model 3) (hz : z ∈ e.target) :
      L z (b i) = U z i := by
    change a.val (e.symm z) (E z (b i)) = a.val (e.symm z) (chartFrame q z i)
    rw [hframe z hz i]
  have hL : ContDiffOn ℝ ∞ L e.target := by
    apply smooth_of_basis L e.target
    intro i
    have h := (original_smooth_iff_chart ℝ T).mp hT q (![i] : Fin 1 → Fin 3)
    apply h.congr
    intro z hz
    rw [hread i z hz]
    apply congrArg (T (e.symm z))
    funext k
    fin_cases k; rfl
  have hA : ContDiffOn ℝ ∞ A e.target :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Model 3) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hL
  have hat := hA.contDiffAt (hopen.mem_nhds hx)
  have hinv (v : TangentSpace (𝓡 3) q) : (E x (f v) : Model 3) = v := by
    let D₀ := mfderiv (𝓡 3) (𝓡 3) c q
    let L₀ : Model 3 →L[ℝ] TangentSpace (𝓡 3) (e.symm x) :=
      mfderivWithin (𝓡 3) (𝓡 3) e.symm (Set.range (⇑(𝓡 3))) x
    have hcomp : L₀.comp D₀ = ContinuousLinearMap.id ℝ (Model 3) :=
      mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3) (x := q) hq
    have heq : E x = L₀ := by
      dsimp only [E, L₀]
      rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds hx),
        ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    rw [heq]
    exact congrArg (fun M : Model 3 →L[ℝ] Model 3 => M v) hcomp
  have hvalue (v : TangentSpace (𝓡 3) q) : A x ![f v] = a.val q v := by
    exact (congrArg (fun u : Model 3 => a.val (e.symm x) u) (hinv v)).trans
      (congrArg (fun p : Complement K => a.val p v) (e.left_inv hq))
  let J₀ : Model 3 [×2]→L[ℝ] ℝ := firstTensor ℝ g D T hT q
  have hJ : ⇑J₀ = J := firstTensor_full_value ℝ g D T hT q
  let H (i j : Fin 3) := ∑ k, christoffel g q x k i j • U x k
  have hsym (i j : Fin 3) : H i j = H j i := by
    apply Finset.sum_congr rfl
    intro k _
    rw [ChartLeviCivita.christoffel_lower_symmetric g q x k i j]
  have hdiff (i j : Fin 3) :
      J₀ ![E x (b i),E x (b j)] =
        fderiv ℝ (fun y => A y ![b j]) x (b i) - H i j := by
    have hnear : (fun y => A y ![b j]) =ᶠ[𝓝 x] fun y => U y j := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hread j y hy
    rw [hnear.fderiv_eq, hframe x hx i, hframe x hx j]
    exact first_chart_row g T hT q i j
  have hb (i j : Fin 3) :
      extDeriv A x ![b i,b j] =
        J₀ ![E x (b i),E x (b j)] - J₀ ![E x (b j),E x (b i)] := by
    rw [exterior_pair (hat.differentiableAt (by simp)) (b i) (b j),
      hdiff i j, hdiff j i, hsym i j, sub_sub_sub_cancel_right]
  have hall := skew_from_basis (extDeriv A x) J₀ (E x) hb
  have hmodel (u v : Model 3) : extDeriv A x ![u,v] =
      J ![E x u,E x v] - J ![E x v,E x u] := by
    rw [← hJ]
    exact hall u v
  have hnative (u v : TangentSpace (𝓡 3) q) :
      extDeriv A x ![f u,f v] = J ![u,v] - J ![v,u] := by
    rw [hmodel, hinv u, hinv v]
  exact ⟨hL, hA, hat, fun _ _ => rfl, hvalue, hmodel, hnative,
    fun i => hvalue (r i), fun i j => hnative (r i) (r j)⟩

end KnotHolonomy.ProofExecution20261113.OriginalPhysicalEndCovectorHasItsActualExteriorJet
