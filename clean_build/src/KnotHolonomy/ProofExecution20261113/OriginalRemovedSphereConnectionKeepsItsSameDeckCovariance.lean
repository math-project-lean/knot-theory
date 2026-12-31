import KnotHolonomy.ProofExecution20261113.SameFundamentalDeckLiftPreservesConnection
import KnotHolonomy.ProofExecution20261113.OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature
import KnotHolonomy.ProofExecution20261113.S4SameReconstructedRoundASD

noncomputable section
open Set Function Manifold Bundle Matrix KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead actualAd)
open scoped _root_.Topology ContDiff Manifold Matrix Matrix.Norms.Elementwise Bundle InnerProductSpace BigOperators
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereConnectionKeepsItsSameDeckCovariance

def ExpectedSamePhysicalDeckRowsGiveTheSameNativeCovector : Prop :=
  let X := S4StereographicMetric.S4;
  let E := S4StereographicMetric.E4;
  let I := 𝓘(ℝ,E);
  let V := OriginalUnitBallDilationPreservesItsActualFormFiberNorms.V;
  let SU2 := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2;
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  let coord := fun (i : Bool) (p : X) =>
    if i then RoundS4CyclicGeometry.chartInfinityOPH p else RoundS4CyclicGeometry.chartZeroOPH p;
  let b := S4StereographicMetric.basis;
  ∀ (ν : ℕ) (move : Multiplicative (ZMod ν) → X → X)
      (O : Multiplicative (ZMod ν) → E ≃ₗᵢ[ℝ] E)
      (τ : Multiplicative (ZMod ν) → SU2)
      (W : Bool → Set X) (C : Bool → Fin 4 → E → V)
      (a : Bool → Fin 2 → Fin 2 → (p : X) → TangentSpace I p →L[ℝ] ℂ),
    (∀ i, IsOpen (W i)) →
    (∀ i, MDifferentiableOn I 𝓘(ℝ,E) (coord i) (W i)) →
    (∀ d, ContMDiff I I ∞ (move d)) →
    (∀ d i p, p ∈ W i → move d p ∈ W i) →
    (∀ d i p, p ∈ W i → coord i (move d p) = O d (coord i p)) →
    (∀ d i p, p ∈ W i → ∀ k : Fin 4,
      (∑ l : Fin 4, (O d (b k)) l • C i l (O d (coord i p))) =
        actualAd (τ d) (C i k (coord i p))) →
    let form := fun i (p : X) (v : TangentSpace I p) => Matrix.of (fun j k => a i j k p v);
    (∀ i p v, p ∈ W i →
      form i p v = ∑ k : Fin 4,
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord i p) (mfderiv I 𝓘(ℝ,E) (coord i) p v)) k •
          matrixRead (C i k (coord i p))) →
    ∀ d i p (v : TangentSpace I p), p ∈ W i →
      form i (move d p) (mfderiv I I (move d) p v) * (τ d : M) =
        (τ d : M) * form i p v

def ExpectedSameRemovedSphereLiftIntertwinesTheSameNativeConnection : Prop :=
  let X := S4StereographicMetric.S4;
  let E := S4StereographicMetric.E4;
  let I := 𝓘(ℝ,E);
  let F := ASDSectors.SU2Model;
  let M := Matrix (Fin 2) (Fin 2) ℂ;
  let SU2 := KnotHolonomy.Analysis.SU2BoundaryPlane.SU2;
  ∀ (ν : ℕ) (N : ASDSectors.NativeSU2Bundle.{0} X)
      (Zℝ : VectorBundleCore ℝ X F Bool) (Zℂ : VectorBundleCore ℂ X F Bool)
      (sm : Zℝ.IsContMDiff I ∞) (move : Multiplicative (ZMod ν) → X → X)
      (τ : Multiplicative (ZMod ν) → SU2)
      (a : Bool → Fin 2 → Fin 2 → (p : X) → TangentSpace I p →L[ℝ] ℂ)
      (A : CovariantDerivative I F N.Fiber),
    (∀ p, move 1 p = p) →
    (∀ d d' p, move (d' * d) p = move d' (move d p)) →
    (∀ d, ContMDiff I I ∞ (move d)) →
    letI : Zℝ.IsContMDiff I ∞ := sm;
    letI : ∀ p : X, NormedAddCommGroup (Zℝ.Fiber p) := fun _ => inferInstanceAs (NormedAddCommGroup F);
    letI : ∀ p : X, NormedSpace ℝ (Zℝ.Fiber p) := fun _ => inferInstanceAs (NormedSpace ℝ F);
    let form := fun i (p : X) (v : TangentSpace I p) => Matrix.of (fun j k => a i j k p v);
    ∀ (AZ : CovariantDerivative I F Zℝ.Fiber)
      (read : ∀ i p, p ∈ Zℂ.baseSet i → N.Fiber p ≃L[ℂ] F)
      (lift : ∀ d p, N.Fiber p ≃ₗᵢ[ℂ] N.Fiber (move d p)),
      N.Fiber = Zℝ.Fiber →
      HEq N.totalTopology Zℝ.toTopologicalSpace →
      HEq N.fiberBundle Zℝ.fiberBundle →
      HEq N.realVectorBundle Zℝ.vectorBundle →
      (∀ p : X, HEq (N.normedFiber p) (inferInstance : NormedAddCommGroup F)) →
      (∀ p : X, HEq (N.realNormedFiber p) (inferInstance : NormedSpace ℝ F)) →
      HEq A AZ →
      Zℝ.toFiberBundleCore = Zℂ.toFiberBundleCore →
      (∀ d i p, p ∈ Zℂ.baseSet i → move d p ∈ Zℂ.baseSet i) →
      (∀ i p (hp : p ∈ Zℂ.baseSet i),
        HEq (fun z : N.Fiber p => read i p hp z)
          (fun z : Zℂ.Fiber p => ((Zℂ.localTriv i) (⟨p,z⟩ : Zℂ.TotalSpace)).2)) →
      (∀ d i p (hp : p ∈ Zℂ.baseSet i) (hm : move d p ∈ Zℂ.baseSet i) v,
        read i (move d p) hm (lift d p v) =
          Matrix.toEuclideanLin (τ d : M) (read i p hp v)) →
      let total := fun d (q : Bundle.TotalSpace F N.Fiber) =>
        Bundle.TotalSpace.mk' F (move d q.proj) (lift d q.proj q.snd);
      (∀ q, total 1 q = q) →
      (∀ d d' q, total (d' * d) q = total d' (total d q)) →
      (∀ d, ContMDiff (I.prod 𝓘(ℝ,F)) (I.prod 𝓘(ℝ,F)) ∞ (total d)) →
      (∀ d i p (v : TangentSpace I p), p ∈ Zℝ.baseSet i →
        form i (move d p) (mfderiv I I (move d) p v) * (τ d : M) =
          (τ d : M) * form i p v) →
      (∀ (i : Bool) (σ : (p : X) → Zℝ.Fiber p) (p : X), p ∈ Zℝ.baseSet i →
        MDifferentiableAt I (I.prod 𝓘(ℝ,F)) (fun q : X => (⟨q,σ q⟩ : Zℝ.TotalSpace)) p →
        ∀ v : TangentSpace I p,
          ((Zℝ.localTriv i) (⟨p,AZ σ p v⟩ : Zℝ.TotalSpace)).2 =
            (show F from mfderiv I 𝓘(ℝ,F)
                (fun q : X => ((Zℝ.localTriv i) (⟨q,σ q⟩ : Zℝ.TotalSpace)).2) p v) +
              Matrix.toEuclideanLin (form i p v) (((Zℝ.localTriv i) (⟨p,σ p⟩ : Zℝ.TotalSpace)).2)) →
      let Sect := (p : X) → N.Fiber p;
      let Smooth := fun s : Sect => ContMDiff I (I.prod 𝓘(ℝ,F)) ∞ (fun p => Bundle.TotalSpace.mk' F p (s p));
      (∀ (d : Multiplicative (ZMod ν)) (s : Sect), Smooth s →
        ∃ t : Sect, Smooth t ∧
          (∀ p, t (move d p) = lift d p (s p)) ∧
          ∀ (p : X) (v : TangentSpace I p),
            A t (move d p) (mfderiv I I (move d) p v) = lift d p (A s p v)) ∧
      (∀ (d : Multiplicative (ZMod ν)) (j : ℕ), (total d)^[j] = total (d^j)) ∧
      (total (Multiplicative.ofAdd (1 : ZMod ν)))^[ν] = id

open Filter

theorem the_same_physical_deck_rows_give_the_same_native_covector :
    ExpectedSamePhysicalDeckRowsGiveTheSameNativeCovector := by
  unfold ExpectedSamePhysicalDeckRowsGiveTheSameNativeCovector
  intro X E I V SU2 M coord b ν move O τ W C a hOpen hDiff hSmooth hMove hCoord hRows
    form hForm d i p v hp
  have hp' : move d p ∈ W i := hMove d i p hp
  have hSource : MDifferentiableAt I 𝓘(ℝ,E) (coord i) p :=
    (hDiff i p hp).mdifferentiableAt ((hOpen i).mem_nhds hp)
  have hTarget : MDifferentiableAt I 𝓘(ℝ,E) (coord i) (move d p) :=
    (hDiff i (move d p) hp').mdifferentiableAt ((hOpen i).mem_nhds hp')
  have hMoveDiff : MDifferentiableAt I I (move d) p :=
    ((hSmooth d) p).mdifferentiableAt (by simp)
  let shift : E →L[ℝ] E := (O d).toContinuousLinearEquiv.toContinuousLinearMap
  have hLocal : (coord i ∘ move d) =ᶠ[𝓝 p] (shift ∘ coord i) :=
    Filter.mem_of_superset ((hOpen i).mem_nhds hp) (fun q hq => hCoord d i q hq)
  let w : E := NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord i p)
    (mfderiv I 𝓘(ℝ,E) (coord i) p v)
  have hDeriv :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (coord i (move d p))
        (mfderiv I 𝓘(ℝ,E) (coord i) (move d p) (mfderiv I I (move d) p v)) = O d w := by
    change mvfderiv I (coord i) (move d p) (mfderiv I I (move d) p v) = O d w
    have hLocalDeriv : mvfderiv I (coord i ∘ move d) p = mvfderiv I (shift ∘ coord i) p := by
      unfold mvfderiv
      rw [hLocal.mfderiv_eq]
      exact ContinuousLinearMap.ext (fun _ => rfl)
    rw [← mvfderiv_comp_apply p hTarget hMoveDiff v, hLocalDeriv,
      mvfderiv_comp_apply p shift.mdifferentiableAt hSource v, mvfderiv_eq_fderiv, shift.fderiv]
    rfl
  have hBasis : (∑ k : Fin 4, w k • b k) = w := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      S4StereographicMetric.basis, b] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w
  have hComponent (l : Fin 4) : (O d w) l = ∑ k : Fin 4, w k * (O d (b k)) l := by
    let row : E →ₗ[ℝ] ℝ := (PiLp.projₗ (β := fun _ : Fin 4 => ℝ) (𝕜 := ℝ) 2 l).comp (O d).toLinearEquiv.toLinearMap
    change row w = ∑ k : Fin 4, w k • row (b k)
    calc
      row w = row (∑ k : Fin 4, w k • b k) := congrArg row hBasis.symm
      _ = ∑ k : Fin 4, w k • row (b k) := by simp only [map_sum, map_smul]
  obtain ⟨_, _, hReadAdd, _, hConj⟩ :=
    OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature.the_original_adjoint_rows_read_the_same_unitary_matrix
  let readLinear : V →ₗ[ℝ] M :=
    { toFun := matrixRead
      map_add' := hReadAdd
      map_smul' := by
        intro c A
        funext j k
        rfl }
  let source := fun k : Fin 4 => C i k (coord i p)
  let target := fun l : Fin 4 => C i l (O d (coord i p))
  have hPulled :
      (∑ l : Fin 4, (O d w) l • readLinear (target l)) =
        ∑ k : Fin 4, w k • readLinear (actualAd (τ d) (source k)) := by
    calc
      _ = ∑ l : Fin 4, ∑ k : Fin 4, w k • ((O d (b k)) l • readLinear (target l)) := by
        apply Finset.sum_congr rfl
        intro l _
        rw [hComponent l, Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro k _
        exact mul_smul _ _ _
      _ = ∑ k : Fin 4, w k • readLinear (∑ l : Fin 4, (O d (b k)) l • target l) := by
        rw [Finset.sum_comm]
        simp only [map_sum, map_smul, Finset.smul_sum]
      _ = ∑ k : Fin 4, w k • readLinear (actualAd (τ d) (source k)) := by
        apply Finset.sum_congr rfl
        intro k _
        rw [show (∑ l : Fin 4, (O d (b k)) l • target l) = actualAd (τ d) (source k)
          from hRows d i p hp k]
  have hInv : (↑((τ d)⁻¹) : M) * (τ d : M) = 1 := by
    have h : ((τ d)⁻¹ * τ d : SU2) = 1 := inv_mul_cancel (τ d)
    exact congrArg (fun u : SU2 => (u : M)) h
  rw [hForm i (move d p) (mfderiv I I (move d) p v) hp', hForm i p v hp, hDeriv, hCoord d i p hp]
  change (∑ l : Fin 4, (O d w) l • readLinear (target l)) * (τ d : M) =
    (τ d : M) * ∑ k : Fin 4, w k • matrixRead (source k)
  rw [hPulled]
  change (∑ k : Fin 4, w k • matrixRead (actualAd (τ d) (source k))) * (τ d : M) =
    (τ d : M) * ∑ k : Fin 4, w k • matrixRead (source k)
  simp only [hConj, Finset.sum_mul, Matrix.smul_mul, mul_assoc, hInv, mul_one,
    Matrix.mul_sum, Matrix.mul_smul]

theorem the_same_removed_sphere_lift_intertwines_the_same_native_connection :
    ExpectedSameRemovedSphereLiftIntertwinesTheSameNativeConnection := by
  unfold ExpectedSameRemovedSphereLiftIntertwinesTheSameNativeConnection
  intro X E I F M SU2 ν N Zℝ Zℂ sm move τ a A hOne hMul hBase
  let _ : Zℝ.IsContMDiff I ∞ := sm
  let _ : ∀ p : X, NormedAddCommGroup (Zℝ.Fiber p) :=
    fun _ => inferInstanceAs (NormedAddCommGroup F)
  let _ : ∀ p : X, NormedSpace ℝ (Zℝ.Fiber p) :=
    fun _ => inferInstanceAs (NormedSpace ℝ F)
  intro form AZ read lift hFiber hTopology hBundle hReal hNorm hRealNorm hA hCore hMove hRead hLift total
    hTotalOne hTotalMul hTotalSmooth hCovector hLocal Sect Smooth
  rcases N with @⟨V, nNorm, nHerm, nRealNorm, nTower, nTopology, nBundle, nComplex, nReal,
    nSmooth, nNormSmooth, nDet, nDetNonzero, nDetNorm, nDetSmooth⟩
  dsimp only at hFiber hTopology hBundle hReal hNorm hRealNorm hA
  subst V
  have hNormFamily : nNorm = (fun _ : X => inferInstanceAs (NormedAddCommGroup F)) :=
    funext fun p => eq_of_heq (hNorm p)
  subst nNorm
  have hRealNormFamily : nRealNorm = (fun _ : X => inferInstanceAs (NormedSpace ℝ F)) :=
    funext fun p => eq_of_heq (hRealNorm p)
  subst nRealNorm
  have hTop : nTopology = Zℝ.toTopologicalSpace := eq_of_heq hTopology
  subst nTopology
  have hFib : nBundle = Zℝ.fiberBundle := eq_of_heq hBundle
  subst nBundle
  have hRealBundle : nReal = Zℝ.vectorBundle := eq_of_heq hReal
  subst nReal
  have hSameConnection : A = AZ := eq_of_heq hA
  subst A
  let G := Multiplicative (ZMod ν)
  let _ : MulAction G X :=
    { smul := move
      one_smul := hOne
      mul_smul := fun d' d p => hMul d d' p }
  let _ : MulAction G Bool :=
    { smul := fun _ i => i
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  let k : G → Bool → X → M := fun d _ _ => (τ d : M)
  let coordC (i : Bool) (p : X) (hp : p ∈ Zℂ.baseSet i) : F ≃L[ℂ] F :=
    (Zℂ.localTriv i).continuousLinearEquivAt ℂ p hp
  have hReadValue (i : Bool) (p : X) (hp : p ∈ Zℂ.baseSet i) (z : F) :
      read i p hp z = coordC i p hp z := by
    exact congrFun (eq_of_heq (hRead i p hp)) z
  let D (d : G) (p : X) : F →L[ℂ] F :=
    let i := Zℂ.indexAt p
    let hp := Zℂ.mem_baseSet_at p
    let hm := hMove d i p hp
    (coordC i (move d p) hm).symm.toContinuousLinearMap.comp
      ((Matrix.toEuclideanLin (τ d : M)).toContinuousLinearMap.comp (coordC i p hp).toContinuousLinearMap)
  have hD (d : G) (p : X) (z : F) : D d p z = lift d p z := by
    let i := Zℂ.indexAt p
    let hp := Zℂ.mem_baseSet_at p
    let hm := hMove d i p hp
    apply (coordC i (move d p) hm).injective
    change (coordC i (move d p) hm) ((coordC i (move d p) hm).symm
      (Matrix.toEuclideanLin (τ d : M) (coordC i p hp z))) = coordC i (move d p) hm (lift d p z)
    rw [ContinuousLinearEquiv.apply_symm_apply, ← hReadValue i p hp z,
      ← hReadValue i (move d p) hm (lift d p z)]
    exact (hLift d i p hp hm z).symm
  let deckChart (C₀ : FiberBundleCore Bool X F) : Prop :=
    ∀ (d : G) (i : Bool) (p : X) (z : F), p ∈ C₀.baseSet i →
      ((C₀.localTriv i) (⟨move d p, D d p z⟩ : C₀.TotalSpace)).2 =
        Matrix.toEuclideanLin (τ d : M) (((C₀.localTriv i) (⟨p,z⟩ : C₀.TotalSpace)).2)
  have hDeckComplex : deckChart Zℂ.toFiberBundleCore := by
    intro d i p z hp
    have hm := hMove d i p hp
    change coordC i (move d p) hm (D d p z) = Matrix.toEuclideanLin (τ d : M) (coordC i p hp z)
    rw [hD, ← hReadValue i (move d p) hm (lift d p z), ← hReadValue i p hp z]
    exact hLift d i p hp hm z
  have hDeckReal : deckChart Zℝ.toFiberBundleCore := hCore.symm ▸ hDeckComplex
  have hBaseSet (i : Bool) : Zℝ.baseSet i = Zℂ.baseSet i :=
    congrArg (fun C₀ : FiberBundleCore Bool X F => C₀.baseSet i) hCore
  have hMoveReal (d : G) (i : Bool) (p : X) (hp : p ∈ Zℝ.baseSet i) :
      move d p ∈ Zℝ.baseSet i :=
    (hBaseSet i).symm ▸ hMove d i p (hBaseSet i ▸ hp)
  have hSmoothCore (d : G) :
      ContMDiff (I.prod 𝓘(ℝ,F)) (I.prod 𝓘(ℝ,F)) ∞
        (fun q : Zℝ.TotalSpace => (⟨move d q.proj, D d q.proj q.snd⟩ : Zℝ.TotalSpace)) := by
    have hTotalEq :
        (fun q : Zℝ.TotalSpace => (⟨move d q.proj, D d q.proj q.snd⟩ : Zℝ.TotalSpace)) = total d := by
      funext q
      change (⟨move d q.proj, D d q.proj q.snd⟩ : Zℝ.TotalSpace) =
        ⟨move d q.proj, lift d q.proj q.snd⟩
      rw [hD]
    rw [hTotalEq]
    exact hTotalSmooth d
  have hEntries (d : G) (i : Bool) (j l : Fin 2) :
      ContMDiffOn I 𝓘(ℝ,ℂ) ∞ (fun p => k d i p j l) (Zℝ.baseSet i) :=
    contMDiff_const.contMDiffOn
  have hDerivative (d : G) (i : Bool) (p : X) (hp : p ∈ Zℝ.baseSet i)
      (v : TangentSpace I p) :
      Matrix.of (fun j l : Fin 2 =>
        (show ℂ from mfderiv I 𝓘(ℝ,ℂ) (fun q => k d i q j l) p v)) =
      k d i p * form i p v - form i (move d p) (mfderiv I I (move d) p v) * k d i p := by
    change Matrix.of (fun j l : Fin 2 =>
        (show ℂ from mfderiv I 𝓘(ℝ,ℂ) (fun _ : X => (τ d : M) j l) p v)) =
      (τ d : M) * form i p v - form i (move d p) (mfderiv I I (move d) p v) * (τ d : M)
    rw [hCovector d i p v hp, sub_self]
    ext j l
    simp [mfderiv_const]
  have hConnection :=
    SameFundamentalDeckLiftPreservesConnection.same_fundamental_deck_lift_intertwines_original_connection
      X Bool G Zℝ Zℂ sm k a D AZ hCore hMoveReal hBase hSmoothCore hDeckReal hEntries
      hDerivative hLocal
  have hPower (d : G) (j : ℕ) : (total d)^[j] = total (d ^ j) := by
    induction j with
    | zero =>
        rw [Function.iterate_zero, pow_zero]
        exact (funext hTotalOne).symm
    | succ j ih =>
        rw [Function.iterate_succ', ih, pow_succ']
        exact (funext (hTotalMul (d ^ j) d)).symm
  refine ⟨?_, hPower, ?_⟩
  · intro d s hs
    let t (p : X) : Zℝ.Fiber p := D d (d⁻¹ • p) (s (d⁻¹ • p))
    have hPush := hConnection d s hs
    refine ⟨t, hPush.1, ?_, ?_⟩
    · intro p
      change D d (d⁻¹ • d • p) (s (d⁻¹ • d • p)) = lift d p (s p)
      rw [inv_smul_smul, hD]
    · intro p v
      exact (hPush.2 p v).trans (hD d p (AZ s p v))
  · have hGenerator : (Multiplicative.ofAdd (1 : ZMod ν)) ^ ν = (1 : G) := by
      change Multiplicative.ofAdd (ν • (1 : ZMod ν)) = Multiplicative.ofAdd 0
      rw [Nat.smul_one_eq_cast, ZMod.natCast_self]
    rw [hPower, hGenerator]
    exact funext hTotalOne

end KnotHolonomy.ProofExecution20261113.OriginalRemovedSphereConnectionKeepsItsSameDeckCovariance
