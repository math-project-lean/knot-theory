import KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
import KnotHolonomy.ProofExecution20261113.OriginalScalarAxisExteriorCyclicUsesItsActualPhysicalTrace

noncomputable section

open Set Filter Function MeasureTheory Manifold Bundle
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise InnerProductSpace Matrix

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 500000

open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.ProofExecution20261113
open FirstCovariantTensor TrivialTensorChartSmoothness

namespace KnotHolonomy.ProofExecution20261113.OriginalScalarChartPullbackHasItsActualCyclicJet

open private scalar_first_chart_row from
  KnotHolonomy.ProofExecution20261113.OriginalScalarSelfDualEndJetHasItsActualCodifferentialRows
open private tailConnection from
  KnotHolonomy.ProofExecution20261113.OriginalASDAllCovariantJetsHaveTheirActualSelfDualReadout
open private exterior_three_value pair_swap cyclic_perm from
  KnotHolonomy.ProofExecution20261113.OriginalScalarAxisExteriorCyclicUsesItsActualPhysicalTrace

/- Read all ordered basis pairs. A left inverse has a finite dimensional
   source, so it is continuous even though it is first constructed in
   the purely algebraic category. -/
private theorem smooth_of_ordered_pairs
    (A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ) (U : Set (Model 4))
    (h : ∀ i j : Fin 4, ContDiffOn ℝ ∞
      (fun z => A z ![EuclideanSpace.basisFun (Fin 4) ℝ i,
        EuclideanSpace.basisFun (Fin 4) ℝ j]) U) :
    ContDiffOn ℝ ∞ A U := by
  classical
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let H := Model 4 [⋀^Fin 2]→L[ℝ] ℝ
  let read : H →ₗ[ℝ] (Fin 4 × Fin 4 → ℝ) :=
    { toFun := fun B p => B ![b p.1,b p.2]
      map_add' := by intro B C; rfl
      map_smul' := by intro r B; rfl }
  have hinj : Function.Injective read := by
    intro B C hBC
    apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin 2 => b.toBasis)
    intro a
    change B (fun i => b (a i)) = C (fun i => b (a i))
    have ht : (fun i : Fin 2 => b (a i)) = ![b (a 0),b (a 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
    exact congrFun hBC (a 0, a 1)
  obtain ⟨R,hR⟩ := read.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  let L := R.toContinuousLinearMap
  have hread : ContDiffOn ℝ ∞ (fun z => read (A z)) U :=
    contDiffOn_pi.mpr fun p => h p.1 p.2
  apply (L.contDiff.comp_contDiffOn hread).congr
  intro z _
  exact (DFunLike.congr_fun hR (A z)).symm

/- Each of the two connection corrections has a partner in a different
   cyclic row. The upper index is the same summation index in both. -/
private theorem cyclic_connection_zero
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i)
    (U : Fin 4 → Fin 4 → ℝ)
    (hU : ∀ i j, U i j = -U j i) (a b c : Fin 4) :
    tailConnection (fun k s => Γ k a s) U b c +
      tailConnection (fun k s => Γ k b s) U c a +
      tailConnection (fun k s => Γ k c s) U a b = 0 := by
  let B (i j l : Fin 4) := ∑ k, Γ k i j • U k l
  have hcor (i j l : Fin 4) :
      tailConnection (fun k s => Γ k i s) U j l = B i j l - B l i j := by
    change B i j l + (∑ k, Γ k i l • U j k) = B i j l - B l i j
    rw [sub_eq_add_neg]
    apply congrArg (B i j l + ·)
    unfold B
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [hΓ k i l, hU j k, smul_neg]
  rw [hcor a b c, hcor b c a, hcor c a b]
  ring

/- The cyclic sum is multilinear on the product of three model spaces.
   Compose every slot with the same inverse derivative before comparing
   the two maps on basis tuples. -/
private theorem cyclic_from_basis
    (B : Model 4 [⋀^Fin 3]→L[ℝ] ℝ) (J : Model 4 [×3]→L[ℝ] ℝ)
    (L : Model 4 →L[ℝ] Model 4)
    (h : ∀ i j k : Fin 4,
      let b := EuclideanSpace.basisFun (Fin 4) ℝ
      B ![b i,b j,b k] =
        J ![L (b i),L (b j),L (b k)] +
        J ![L (b j),L (b k),L (b i)] +
        J ![L (b k),L (b i),L (b j)]) :
    ∀ u v w : Model 4, B ![u,v,w] =
      J ![L u,L v,L w] + J ![L v,L w,L u] + J ![L w,L u,L v] := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let R : Model 4 [×3]→L[ℝ] ℝ := J.compContinuousLinearMap (fun _ => L)
  let C : Model 4 [×3]→L[ℝ] ℝ :=
    R + R.domDomCongr cyclic_perm + R.domDomCongr cyclic_perm.symm
  have hR (u v w : Model 4) : R ![u,v,w] = J ![L u,L v,L w] := by
    change J (fun i => L (![u,v,w] i)) = _
    apply congrArg J
    funext i
    fin_cases i <;> rfl
  have hC (u v w : Model 4) : C ![u,v,w] =
      J ![L u,L v,L w] + J ![L v,L w,L u] + J ![L w,L u,L v] := by
    let t : Fin 3 → Model 4 := ![u,v,w]
    have h₁ : t ∘ cyclic_perm = ![v,w,u] := by
      funext i
      fin_cases i <;> rfl
    have h₂ : t ∘ cyclic_perm.symm = ![w,u,v] := by
      funext i
      fin_cases i <;> rfl
    change R ![u,v,w] + R (t ∘ cyclic_perm) + R (t ∘ cyclic_perm.symm) = _
    rw [h₁, h₂, hR, hR, hR]
  have heq : B.toContinuousMultilinearMap = C := by
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    apply Module.Basis.ext_multilinear (fun _ : Fin 3 => b.toBasis)
    intro a
    change B (fun i => b (a i)) = C (fun i => b (a i))
    have ht : (fun i : Fin 3 => b (a i)) = ![b (a 0),b (a 1),b (a 2)] := by
      funext i
      fin_cases i <;> rfl
    rw [ht, hC]
    exact h (a 0) (a 1) (a 2)
  intro u v w
  change B.toContinuousMultilinearMap ![u,v,w] = _
  rw [heq, hC]

/-- Exterior differentiation of the actual scalar two-form in its own
    chart gives the cyclic first covariant jet. Both the inverse and
    forward descriptions use derivatives at the specified centre. -/
theorem scalar_chart_pullback_has_its_actual_cyclic_jet :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    ∀ q : P,
      let e := extChartAt (𝓡 4) q;
      let x := e q;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z;
      let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun z => (β (e.symm z)).compContinuousLinearMap (E z);
      let c := chartAt (Model 4) q;
      let f : TangentSpace (𝓡 4) q → Model 4 := fun v => mfderiv (𝓡 4) (𝓡 4) c q v;
      let J := CovariantSobolev.jetAt ℝ g Dref T 1 q;
      ContDiffOn ℝ ∞ A e.target ∧
      ContDiffAt ℝ ∞ A x ∧
      (∀ v : Fin 2 → TangentSpace (𝓡 4) q, A x (f ∘ v) = β q v) ∧
      (∀ u v w : Model 4, extDeriv A x ![u,v,w] =
        J ![E x u,E x v,E x w] + J ![E x v,E x w,E x u] + J ![E x w,E x u,E x v]) ∧
      ∀ u v w : TangentSpace (𝓡 4) q, extDeriv A x ![f u,f v,f w] =
        J ![u,v,w] + J ![v,w,u] + J ![w,u,v] := by
  classical
  intro K disk G g P
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro Dref β T hT q e x E A c f J
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  let U (z : Model 4) (i j : Fin 4) :=
    T (e.symm z) ![chartFrame q z i,chartFrame q z j]
  have hq : q ∈ e.source := mem_extChartAt_source q
  have hx : x ∈ e.target := e.map_source hq
  have hopen : IsOpen e.target := isOpen_extChartAt_target q
  have hframe (z : Model 4) (hz : z ∈ e.target) (i : Fin 4) :
      E z (b i) = chartFrame q z i := by
    dsimp only [E]
    rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds hz)]
    rfl
  have hpair (i j : Fin 4) (z : Model 4) (hz : z ∈ e.target) :
      A z ![b i,b j] = U z i j := by
    change β (e.symm z) (E z ∘ ![b i,b j]) =
      β (e.symm z) ![chartFrame q z i,chartFrame q z j]
    apply congrArg (β (e.symm z))
    funext k
    fin_cases k
    · exact hframe z hz i
    · exact hframe z hz j
  have hsmooth : ContDiffOn ℝ ∞ A e.target := by
    apply smooth_of_ordered_pairs A e.target
    intro i j
    have h := (original_smooth_iff_chart ℝ T).mp hT q (![i,j] : Fin 2 → Fin 4)
    apply h.congr
    intro z hz
    rw [hpair i j z hz]
    apply congrArg (T (e.symm z))
    funext k
    fin_cases k <;> rfl
  have hat : ContDiffAt ℝ ∞ A x := hsmooth.contDiffAt (hopen.mem_nhds hx)
  have hinv (v : TangentSpace (𝓡 4) q) : (E x (f v) : Model 4) = v := by
    let D := mfderiv (𝓡 4) (𝓡 4) c q
    let L : Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm x) :=
      mfderivWithin (𝓡 4) (𝓡 4) e.symm (Set.range (⇑(𝓡 4))) x
    have hcomp : L.comp D = ContinuousLinearMap.id ℝ (Model 4) :=
      mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 4) (x := q) hq
    have heq : E x = L := by
      dsimp only [E, L]
      rw [mfderivWithin_of_mem_nhds (hopen.mem_nhds hx),
        ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    rw [heq]
    exact congrArg (fun M : Model 4 →L[ℝ] Model 4 => M v) hcomp
  have hvalue (v : Fin 2 → TangentSpace (𝓡 4) q) : A x (f ∘ v) = β q v := by
    have hv : (fun i => (E x (f (v i)) : Model 4)) = (v : Fin 2 → Model 4) :=
      funext fun i => hinv (v i)
    have heval : (fun t : Fin 2 → Model 4 => β (e.symm x) t)
        (fun i => E x (f (v i))) = β (e.symm x) v :=
      congrArg (fun t : Fin 2 → Model 4 => β (e.symm x) t) hv
    exact heval.trans (congrArg (fun p : P => β p v) (e.left_inv hq))
  refine ⟨hsmooth, hat, hvalue, ?_⟩
  let J₀ : Model 4 [×3]→L[ℝ] ℝ := firstTensor ℝ g Dref T hT q
  have hJ : ⇑J₀ = J := firstTensor_full_value ℝ g Dref T hT q
  let Γ := christoffel g q x
  let H (a i j : Fin 4) := tailConnection (fun k s => Γ k a s) (U x) i j
  have hskew (i j : Fin 4) : U x i j = -U x j i := by
    rw [← hpair i j x hx, ← hpair j i x hx]
    exact pair_swap (A x) (b i) (b j)
  have hzero (a i j : Fin 4) : H a i j + H i j a + H j a i = 0 :=
    cyclic_connection_zero Γ (ChartLeviCivita.christoffel_lower_symmetric g q x)
      (U x) hskew a i j
  have hdiff (a i j : Fin 4) :
      J₀ ![E x (b a),E x (b i),E x (b j)] =
        fderiv ℝ (fun y => A y ![b i,b j]) x (b a) - H a i j := by
    have hnear : (fun y => A y ![b i,b j]) =ᶠ[𝓝 x] fun y => U y i j := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hpair i j y hy
    rw [hnear.fderiv_eq, hframe x hx a, hframe x hx i, hframe x hx j]
    exact scalar_first_chart_row g T hT q a i j
  have hb (i j k : Fin 4) :
      extDeriv A x ![b i,b j,b k] =
        J₀ ![E x (b i),E x (b j),E x (b k)] +
        J₀ ![E x (b j),E x (b k),E x (b i)] +
        J₀ ![E x (b k),E x (b i),E x (b j)] := by
    rw [exterior_three_value (hat.differentiableAt (by simp)) (b i) (b j) (b k),
      hdiff i j k, hdiff j k i, hdiff k i j]
    linarith only [hzero i j k]
  have hall := cyclic_from_basis (extDeriv A x) J₀ (E x) hb
  have hmodel (u v w : Model 4) : extDeriv A x ![u,v,w] =
      J ![E x u,E x v,E x w] + J ![E x v,E x w,E x u] + J ![E x w,E x u,E x v] := by
    rw [← hJ]
    exact hall u v w
  refine ⟨hmodel, ?_⟩
  intro u v w
  rw [hmodel, hinv u, hinv v, hinv w]

private theorem checkedExpected :
  ∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G),
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  let Dref := trivialNativeCovariantDerivative (M := P) (𝓡 4) ℝ;
  ∀ (β : ∀ q : P, TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] ℝ),
    let T := fun q => (β q).toContinuousMultilinearMap;
    CovariantSobolev.SmoothTensor ℝ T →
    ∀ q : P,
      let e := extChartAt (𝓡 4) q;
      let x := e q;
      let E : ∀ z : Model 4, Model 4 →L[ℝ] TangentSpace (𝓡 4) (e.symm z) :=
        fun z => mfderivWithin (𝓡 4) (𝓡 4) e.symm e.target z;
      let A : Model 4 → Model 4 [⋀^Fin 2]→L[ℝ] ℝ :=
        fun z => (β (e.symm z)).compContinuousLinearMap (E z);
      let c := chartAt (Model 4) q;
      let f : TangentSpace (𝓡 4) q → Model 4 := fun v => mfderiv (𝓡 4) (𝓡 4) c q v;
      let J := CovariantSobolev.jetAt ℝ g Dref T 1 q;
      ContDiffOn ℝ ∞ A e.target ∧
      ContDiffAt ℝ ∞ A x ∧
      (∀ v : Fin 2 → TangentSpace (𝓡 4) q, A x (f ∘ v) = β q v) ∧
      (∀ u v w : Model 4, extDeriv A x ![u,v,w] =
        J ![E x u,E x v,E x w] + J ![E x v,E x w,E x u] + J ![E x w,E x u,E x v]) ∧
      ∀ u v w : TangentSpace (𝓡 4) q, extDeriv A x ![f u,f v,f w] =
        J ![u,v,w] + J ![v,w,u] + J ![w,u,v] := scalar_chart_pullback_has_its_actual_cyclic_jet

end KnotHolonomy.ProofExecution20261113.OriginalScalarChartPullbackHasItsActualCyclicJet
