import KnotHolonomy.ProofExecution20261113.OriginalFinitePhysicalEndPrimitiveReadsItsActualSpacetimeCurl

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

open OriginalFinitePhysicalEndPrimitiveReadsItsActualSpacetimeCurl

namespace KnotHolonomy.ProofExecution20261113.OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive

private abbrev Plane4 := Model 4
private abbrev Cylinder := ℝ × Model 3
private abbrev ProductOne := Cylinder [⋀^Fin 1]→L[ℝ] ℂ
private abbrev ProductTwo := Cylinder [⋀^Fin 2]→L[ℝ] ℂ

/- At degree one, pullback is ordinary composition of continuous linear
   maps in the singleton equivalences. No global smoothness of the
   inverse coordinate map is used here. -/
private theorem repackage
    (A : ProductOne) (D : Plane4 →L[ℝ] Cylinder) :
    let I := ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := Cylinder) (F := ℂ) (0 : Fin 1)
    let R := ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := Plane4) (F := ℂ) (0 : Fin 1)
    A.compContinuousLinearMap D = R ((I.symm A).comp D) := by
  intro I R
  calc
    _ = (I (I.symm A)).compContinuousLinearMap D := by rw [I.apply_symm_apply]
    _ = _ := by
      apply ContinuousAlternatingMap.ext
      intro v
      rfl

private theorem pull_smooth
    {O : Set Plane4} {U : Set Cylinder}
    {J : Plane4 → Cylinder} {B : Cylinder → ProductOne}
    (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hmap : MapsTo J O U) (hB : ContDiffOn ℝ ∞ B U) :
    ContDiffOn ℝ ∞
      (fun y => (B (J y)).compContinuousLinearMap (fderiv ℝ J y)) O := by
  let I := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := Cylinder) (F := ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let R := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := Plane4) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap
  have hI : ContDiffOn ℝ ∞ (fun y => I (B (J y))) O :=
    I.contDiff.comp_contDiffOn (hB.comp hJ hmap)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ J) O :=
    hJ.fderiv_of_isOpen hO (by simp)
  have hR : ContDiffOn ℝ ∞
      (fun y => R ((I (B (J y))).comp (fderiv ℝ J y))) O :=
    R.contDiff.comp_contDiffOn (hI.clm_comp hD)
  exact hR.congr (fun y _ => repackage _ _)

private theorem pull_exterior
    {O : Set Plane4} {U : Set Cylinder}
    {J : Plane4 → Cylinder} {B : Cylinder → ProductOne}
    (hO : IsOpen O) (hJ : ContDiffOn ℝ ∞ J O)
    (hmap : MapsTo J O U) (hB : ∀ p ∈ U, ContDiffAt ℝ ∞ B p) :
    ∀ y ∈ O,
      extDeriv (fun a => (B (J a)).compContinuousLinearMap (fderiv ℝ J a)) y =
        (extDeriv B (J y)).compContinuousLinearMap (fderiv ℝ J y) := by
  intro y hy
  have hD : DifferentiableAt ℝ B (J y) :=
    (hB _ (hmap hy)).differentiableAt (by simp)
  exact extDeriv_pullback hD (hJ.contDiffAt (hO.mem_nhds hy)) (by simp)

private theorem one_pull_read
    (A : ProductOne) (D : Plane4 →L[ℝ] Cylinder) (v : Plane4) :
    A.compContinuousLinearMap D ![v] = A ![D v] := by
  change A (D ∘ ![v]) = _
  apply congrArg A
  funext i
  fin_cases i
  rfl

private theorem two_pull_read
    (A : ProductTwo) (D : Plane4 →L[ℝ] Cylinder) (u v : Plane4) :
    A.compContinuousLinearMap D ![u,v] = A ![D u,D v] := by
  change A (D ∘ ![u,v]) = _
  apply congrArg A
  funext i
  fin_cases i <;> rfl

private theorem one_time
    (A : ProductOne) (σ : ℝ) :
    A ![(σ,0)] = σ • A ![(1,0)] := by
  let v : Fin 1 → Cylinder := ![(1,0)]
  have h : ![((σ,0) : Cylinder)] = update v 0 (σ • v 0) := by
    funext i
    fin_cases i
    simp [v]
  rw [h, A.map_update_smul, update_eq_self]

private theorem two_time
    (A : ProductTwo) (σ : ℝ) (a : Cylinder) :
    A ![(σ,0),a] = σ • A ![(1,0),a] := by
  let v : Fin 2 → Cylinder := ![(1,0),a]
  have h : ![((σ,0) : Cylinder),a] = update v 0 (σ • v 0) := by
    funext i
    fin_cases i <;> simp [v]
  rw [h, A.map_update_smul, update_eq_self]

/- Use the same derivative for all six entries. The time sign acts
   once in a mixed pair and never in the spatial block. -/
private theorem transport_frame
    (D : Plane4 →L[ℝ] Cylinder) (A : ProductOne) (T : ProductTwo)
    (X : Fin 3 → Cylinder) (f : Fin 4 → Plane4) (σ : ℝ)
    (value velocity curl : EuclideanSpace ℝ (Fin 3))
    (ht : D (f 0) = (σ,0))
    (hs : ∀ i : Fin 3, D (f i.succ) = X i)
    (hzero : A ![(1,0)] = 0)
    (hv : ∀ i, A ![X i] = (value i : ℂ))
    (hd : ∀ i, T ![(1,0),X i] = (velocity i : ℂ))
    (hc₀ : T ![X 1,X 2] = (curl 0 : ℂ))
    (hc₁ : T ![X 2,X 0] = (curl 1 : ℂ))
    (hc₂ : T ![X 0,X 1] = (curl 2 : ℂ)) :
    let a := A.compContinuousLinearMap D
    let c := T.compContinuousLinearMap D
    a ![f 0] = 0 ∧
    (∀ i : Fin 3, a ![f i.succ] = (value i : ℂ)) ∧
    (∀ i : Fin 3, c ![f 0,f i.succ] = σ • (velocity i : ℂ)) ∧
    (∀ i : Fin 3, c ![f i.succ,f 0] = -(σ • (velocity i : ℂ))) ∧
    (∀ i : Fin 3,
      ![c ![f 2,f 3],c ![f 3,f 1],c ![f 1,f 2]] i = (curl i : ℂ)) := by
  intro a c
  have hval (i : Fin 3) : a ![f i.succ] = (value i : ℂ) := by
    dsimp only [a]
    rw [one_pull_read, hs, hv]
  have hmix (i : Fin 3) : c ![f 0,f i.succ] = σ • (velocity i : ℂ) := by
    dsimp only [c]
    rw [two_pull_read, ht, hs, two_time, hd]
  have hpair (i j : Fin 3) :
      c ![f i.succ,f j.succ] = T ![X i,X j] := by
    dsimp only [c]
    rw [two_pull_read, hs, hs]
  refine ⟨?_, hval, hmix, ?_, ?_⟩
  · dsimp only [a]
    rw [one_pull_read, ht, one_time, hzero, smul_zero]
  · intro i
    rw [← hmix i]
    have hswap : ![f i.succ,f 0] =
        ![f 0,f i.succ] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext j
      fin_cases j <;> rfl
    rw [hswap]
    exact c.toAlternatingMap.map_swap (v := ![f 0,f i.succ]) (i := 0) (j := 1) (by decide)
  · intro i
    fin_cases i
    · exact (hpair 1 2).trans hc₀
    · exact (hpair 2 0).trans hc₁
    · exact (hpair 0 1).trans hc₂

/- The actual pulled back two-form is smooth and closed locally. This
   provides the regularity of the subtracted term in the cutoff germ,
   even when J has no regularity outside O. -/
private theorem local_two_jet
    {O : Set Plane4} (hO : IsOpen O)
    {A : Plane4 → Plane4 [⋀^Fin 1]→L[ℝ] ℂ}
    {T : Plane4 → Plane4 [⋀^Fin 2]→L[ℝ] ℂ}
    (hA : ContDiffOn ℝ ∞ A O)
    (he : ∀ y ∈ O, extDeriv A y = T y) :
    ContDiffOn ℝ ∞ (extDeriv A) O ∧
    ContDiffOn ℝ ∞ T O ∧
    (∀ y ∈ O, extDeriv (extDeriv A) y = 0) ∧
    (∀ y ∈ O, extDeriv T y = 0) := by
  let alt := ContinuousAlternatingMap.alternatizeUncurryFinCLM
    (n := 1) ℝ Plane4 ℂ
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ A) O :=
    hA.fderiv_of_isOpen hO (by simp)
  have hDA : ContDiffOn ℝ ∞ (extDeriv A) O := by
    change ContDiffOn ℝ ∞ (fun y => alt (fderiv ℝ A y)) O
    exact alt.contDiff.comp_contDiffOn hD
  have hT : ContDiffOn ℝ ∞ T O :=
    hDA.congr (fun y hy => (he y hy).symm)
  have hclosed (y : Plane4) (hy : y ∈ O) :
      extDeriv (extDeriv A) y = 0 :=
    extDeriv_extDeriv_apply (hA.contDiffAt (hO.mem_nhds hy)) (by simp)
  refine ⟨hDA,hT,hclosed,?_⟩
  intro y hy
  have hg : T =ᶠ[𝓝 y] extDeriv A := by
    filter_upwards [hO.mem_nhds hy] with a ha
    exact (he a ha).symm
  rw [← hclosed y hy]
  exact congrArg (ContinuousAlternatingMap.alternatizeUncurryFinCLM
    (n := 2) ℝ Plane4 ℂ) (hg.fderiv_eq (𝕜 := ℝ))

/-- The ordinary chart recovers the physical time and spatial slots from the same finite primitive. -/
theorem ordinary_end_pullback_reads_its_actual_physical_primitive :
∀ (K : Representative) (ν : ℕ) (hn : (ν : ℝ) ≠ 0)
    (m : ℕ) (b : Fin m → Core K ν hn) (w : Fin m → ℝ → ℝ),
  (∀ i, ContDiff ℝ ∞ (w i)) →
  ∀ q : Complement K,
  let e := extChartAt (𝓡 3) q;
  let x := e q;
  let E : ∀ z : Model 3, Model 3 →L[ℝ] TangentSpace (𝓡 3) (e.symm z) :=
    fun z => mfderivWithin (𝓡 3) (𝓡 3) e.symm e.target z;
  let L := fun i z => ((b i).val (e.symm z)).comp (E z);
  let P := ℝ × Model 3;
  let U : Set P := Set.univ ×ˢ e.target;
  let spaceProj := ContinuousLinearMap.snd ℝ ℝ (Model 3);
  let B : P → P [⋀^Fin 1]→L[ℝ] ℂ := fun z =>
    ∑ i, w i z.1 • ContinuousAlternatingMap.ofSubsingleton ℝ P ℂ (0 : Fin 1)
      (Complex.ofRealCLM.comp ((L i z.2).comp spaceProj));
  let g : TangentSpace (𝓡 3) q → Model 3 :=
    fun v => mfderiv (𝓡 3) (𝓡 3) (chartAt (Model 3) q) q v;
  let lift := fun v => ((0 : ℝ), g v);
  let r := patchedConeFrame K (ν : ℝ) 1 q;
  let X := fun j => lift (r j);
  let V := EuclideanSpace ℝ (Fin 3);
  let value := fun t => ∑ i, w i t • valueRead K ν (b i).val q;
  let velocity := fun t => ∑ i, deriv (w i) t • valueRead K ν (b i).val q;
  let curl := fun t => ∑ i, w i t •
    (let T := jetRead K ν hn (b i).val q
     (WithLp.toLp 2 ![T (1,2) - T (2,1), T (2,0) - T (0,2), T (0,1) - T (1,0)] : V));
  ∀ (O : Set (Model 4)) (J : Model 4 → P) (z : Model 4)
    (t σ : ℝ) (f : Fin 4 → Model 4),
    IsOpen O → z ∈ O → ContDiffOn ℝ ∞ J O → MapsTo J O U →
    J z = (t,x) →
    fderiv ℝ J z (f 0) = (σ,0) →
    (∀ i : Fin 3, fderiv ℝ J z (f i.succ) = X i) →
    let B₀ := fun y => (B (J y)).compContinuousLinearMap (fderiv ℝ J y)
    ContDiffOn ℝ ∞ B₀ O ∧
    (∀ y ∈ O, extDeriv B₀ y =
      (extDeriv B (J y)).compContinuousLinearMap (fderiv ℝ J y)) ∧
    ContDiffOn ℝ ∞ (extDeriv B₀) O ∧
    ContDiffOn ℝ ∞ (fun y => (extDeriv B (J y)).compContinuousLinearMap (fderiv ℝ J y)) O ∧
    (∀ y ∈ O, extDeriv (extDeriv B₀) y = 0) ∧
    (∀ y ∈ O, extDeriv (fun a =>
      (extDeriv B (J a)).compContinuousLinearMap (fderiv ℝ J a)) y = 0) ∧
    (∀ y : Model 4, ∀ v : Model 4,
      B₀ y ![v] = ∑ i, w i (J y).1 •
        (((b i).val (e.symm (J y).2) (E (J y).2 (fderiv ℝ J y v).2) : ℝ) : ℂ)) ∧
    (∀ᶠ y in 𝓝 z, ∀ u v : Model 4,
      extDeriv B₀ y ![u,v] = extDeriv B (J y) ![fderiv ℝ J y u,fderiv ℝ J y v]) ∧
    (∀ (v : Model 4) (a : TangentSpace (𝓡 3) q),
      fderiv ℝ J z v = lift a →
      B₀ z ![v] = ∑ i, w i t • (((b i).val q a : ℝ) : ℂ)) ∧
    (∀ (v : Model 4) (a : TangentSpace (𝓡 3) q),
      fderiv ℝ J z v = lift a →
      extDeriv B₀ z ![f 0,v] =
        σ • (∑ i, deriv (w i) t • (((b i).val q a : ℝ) : ℂ))) ∧
    (∀ (u v : Model 4) (a c : TangentSpace (𝓡 3) q),
      fderiv ℝ J z u = lift a → fderiv ℝ J z v = lift c →
      let T := fun i => jetAt ℝ (BoundaryConeMetric.metric K (ν : ℝ) hn)
        (trivialNativeCovariantDerivative (M := Complement K) (𝓡 3) ℝ) (tensor (b i).val) 1 q
      extDeriv B₀ z ![u,v] = ∑ i, w i t • ((T i ![a,c] - T i ![c,a] : ℝ) : ℂ)) ∧
    B₀ z ![f 0] = 0 ∧
    (∀ i : Fin 3, B₀ z ![f i.succ] = (value t i : ℂ)) ∧
    (∀ i : Fin 3, extDeriv B₀ z ![f 0,f i.succ] = σ • (velocity t i : ℂ)) ∧
    (∀ i : Fin 3, extDeriv B₀ z ![f i.succ,f 0] = -(σ • (velocity t i : ℂ))) ∧
    (∀ i : Fin 3,
      ![extDeriv B₀ z ![f 2,f 3],extDeriv B₀ z ![f 3,f 1],
        extDeriv B₀ z ![f 1,f 2]] i = (curl t i : ℂ)) := by
  classical
  intro K ν hn m b w hw q e x E L P U spaceProj B g lift r X V value velocity curl
    O J z t σ f hO hz hJ hmap hc htime hspace B₀
  obtain ⟨hB,hAt,hread,hzero,hval,hvel,hjet,hframe⟩ :=
    finite_physical_end_primitive_reads_its_actual_spacetime_curl K ν hn m b w hw q
  have hs : ContDiffOn ℝ ∞ B₀ O :=
    pull_smooth hO hJ hmap hB
  have hd : ∀ y ∈ O, extDeriv B₀ y =
      (extDeriv B (J y)).compContinuousLinearMap (fderiv ℝ J y) :=
    pull_exterior hO hJ hmap hAt
  have hone (y v : Model 4) :
      B₀ y ![v] = B (J y) ![fderiv ℝ J y v] :=
    one_pull_read (B (J y)) (fderiv ℝ J y) v
  have htwo (y : Model 4) (hy : y ∈ O) (u v : Model 4) :
      extDeriv B₀ y ![u,v] = extDeriv B (J y) ![fderiv ℝ J y u,fderiv ℝ J y v] := by
    rw [hd y hy]
    exact two_pull_read _ _ _ _
  /- At the centre substitutions are made after differentiating the
     pullback. Equality at one point alone does not identify germs. -/
  have hcenter : B₀ z = (B (t,x)).compContinuousLinearMap (fderiv ℝ J z) := by
    change (B (J z)).compContinuousLinearMap (fderiv ℝ J z) = _
    rw [hc]
  have hcenterD : extDeriv B₀ z =
      (extDeriv B (t,x)).compContinuousLinearMap (fderiv ℝ J z) := by
    rw [hd z hz, hc]
  obtain ⟨hDA,hT,hclosed,hclosedT⟩ :=
    local_two_jet (T := fun y =>
      (extDeriv B (J y)).compContinuousLinearMap (fderiv ℝ J y)) hO hs hd
  refine ⟨hs,hd,hDA,hT,hclosed,hclosedT,?_,?_,?_,?_,?_,?_⟩
  · intro y v
    exact (hone y v).trans (hread (J y) (fderiv ℝ J y v))
  · filter_upwards [hO.mem_nhds hz] with y hy
    exact htwo y hy
  · intro v a ha
    rw [hone, hc, ha]
    exact hval t a
  · intro v a ha
    rw [htwo z hz, hc, htime, ha, two_time]
    exact congrArg (fun c : ℂ => σ • c) (hvel t a)
  · intro u v a c ha hcv T
    rw [htwo z hz, hc, ha, hcv]
    exact hjet t a c
  · obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hframe t
    rw [hcenterD, hcenter]
    exact transport_frame (fderiv ℝ J z) (B (t,x)) (extDeriv B (t,x))
      X f σ (value t) (velocity t) (curl t)
      htime hspace (hzero (t,x)) h₁ h₂ h₃ h₄ h₅

end KnotHolonomy.ProofExecution20261113.OriginalOrdinaryEndPullbackReadsItsActualPhysicalPrimitive
