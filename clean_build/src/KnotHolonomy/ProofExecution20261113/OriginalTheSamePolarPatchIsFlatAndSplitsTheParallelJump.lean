import KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
import KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 159000
set_option maxHeartbeats 780000000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100

open Set Function Manifold Bundle FiberBundle Filter NormedSpace
open scoped Topology Manifold ContDiff Quaternion Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport FlatCorrespondence GaugeGeometry ManifoldConnections
open SingularAnalysis SingularAnalysis.FixedCone SphereIntegration FixedConeBridge FixedConeFamilyBridge
open KnotHolonomy.FullContracts20261013.FloerConstruction.SmoothFlat
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module
open private Raw Smooth Read readFlat BoundedExact D from
  KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open private Partition Partition.U Partition.cost Partition.mix spin δ from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open KnotHolonomy.ProofExecution20261113.OriginalLocalFlatAndExactGermsGiveTheirActualGlobalObjects
open KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects
open private Partition.χ Partition.sm Partition.isOpen Partition.covers Partition.mass
  Partition.nn Partition.supported Partition.mix_estimate Partition.mix_affine Partition.mix_pure
  Partition.mix_close spinL unitarity spin_norm spin_re spin_mul spin_sub spin_un unspin
  spin_sm mul_sm star_sm spin_grad inv_spin_grad δ_mul δ_sub δ_germ δ_patch patch patch_eq
  normalize_smooth normalize_bound from
  KnotHolonomy.ProofExecution20261113.OriginalOnePartitionControlsBothCovariantDefects

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump

universe u

variable {K : Representative} {I : Type u} [Fintype I]

private abbrev Fam (K : Representative) (I : Type u) := I → Complement K → ℍ
private abbrev Pair (K : Representative) (I : Type u) := I → I → Complement K → ℍ

private def UnitFam (P : Partition K I) (g : Fam K I) :=
  ∀ i p, p ∈ Partition.U P i → Smooth (g i) p ∧ ‖g i p‖ = 1

private structure Model (P : Partition K I) (B : I → Raw K) (H : Pair K I) : Prop where
  regular : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j →
    Smooth (H i j) p ∧ ‖H i j p‖ = 1 ∧ ∀ v, δ (B i) (B j) (H i j) p v = 0
  comp : ∀ i j k p, p ∈ Partition.U P i → p ∈ Partition.U P j → p ∈ Partition.U P k → H i j p * H j k p = H i k p

private def Near (P : Partition K I) (H : Pair K I) (g : Fam K I) (d : ℝ) :=
  ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖g i p * star (g j p) - H i j p‖ ≤ d

private structure Patched (P : Partition K I) (B : I → Raw K) (H : Pair K I)
    (V : Fam K I) (C : Raw K) : Prop where
  unit : UnitFam P V
  comp : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → V i p = H i j p * V j p
  flat : ∀ i p, p ∈ Partition.U P i → ∀ v, δ (B i) C (V i) p v = 0

private def mixGauge (P : Partition K I) (H : Pair K I) (g : Fam K I) (i : I) :=
  Partition.mix P (fun j q => H i j q * g j q)

private def polar (P : Partition K I) (H : Pair K I) (g : Fam K I) : Fam K I :=
  fun i q => normalize (mixGauge P H g i q)

variable {P : Partition K I} {B : I → Raw K} {H : Pair K I} {g : Fam K I}
    {p : Complement K} {i j : I}

private theorem close {d : ℝ} (hg : UnitFam P g) (hne : Near P H g d)
    (hi : p ∈ Partition.U P i) (hj : p ∈ Partition.U P j) :
    ‖H i j p * g j p - g i p‖ ≤ d := by
  have hn := (hg j p hj).2
  have he : H i j p * g j p - g i p = (H i j p - g i p * star (g j p)) * g j p := by
    rw [sub_mul,mul_assoc,(unitarity hn).1,mul_one]
  rw [he,norm_mul,hn,mul_one,norm_sub_rev]
  exact hne i j p hi hj

private theorem mix_regular (hH : Model P B H) (hg : UnitFam P g)
    (hne : Near P H g (1/2)) (hi : p ∈ Partition.U P i) :
    Smooth (mixGauge P H g i) p ∧ 1/2 ≤ ‖mixGauge P H g i p‖ ∧ mixGauge P H g i p ≠ 0 := by
  let F : Fam K I := fun j q => H i j q * g j q
  have hs (j) (hj : p ∈ Partition.U P j) : Smooth (F j) p :=
    mul_sm (hH.regular i j p hi hj).1 (hg j p hj).1
  have hc : ‖mixGauge P H g i p - g i p‖ ≤ 1/2 :=
    Partition.mix_close P F (g i p) (1/2) (fun j hj => close hg hne hi hj)
  have h := norm_sub_norm_le (g i p) (mixGauge P H g i p)
  rw [(hg i p hi).2,norm_sub_rev] at h
  have hb : 1/2 ≤ ‖mixGauge P H g i p‖ := by linarith
  have hmix := partition_covariant_bound (Partition.U P) (Partition.χ P) (Partition.isOpen P) (Partition.covers P)
    (Partition.sm P) (Partition.nn P) (Partition.mass P) (Partition.supported P) p (B i) (B i) F 0
  exact ⟨(hmix.1 hs).1,hb,norm_pos_iff.mp (by linarith)⟩

private theorem polar_unit (hH : Model P B H) (hg : UnitFam P g)
    (hne : Near P H g (1/2)) : UnitFam P (polar P H g) := by
  intro i p hi
  obtain ⟨hs,_,hn⟩ := mix_regular hH hg hne hi
  exact ⟨normalize_smooth hs hn,norm_normalize hn⟩

private theorem polar_comp (hH : Model P B H) (g : Fam K I)
    (hi : p ∈ Partition.U P i) (hj : p ∈ Partition.U P j) :
    polar P H g i p = H i j p * polar P H g j p := by
  have he : mixGauge P H g i p = H i j p * mixGauge P H g j p := by
    let L := (ContinuousLinearMap.mul ℝ ℍ (H i j p)).toLinearMap
    refine (Partition.mix_affine P (fun k q => H i k q * g k q) (fun k q => H j k q * g k q)
      0 L (p := p) ?_).trans (zero_add _)
    intro k hk
    change H i k p * g k p = 0 + H i j p * (H j k p * g k p)
    rw [zero_add,← mul_assoc,hH.comp i j k p hi hj hk]
  unfold polar
  rw [he]
  unfold NormedSpace.normalize
  rw [norm_mul,(hH.regular i j p hi hj).2.1,
    one_mul,mul_smul_comm]

private theorem polar_bound (hH : Model P B H) (hg : UnitFam P g)
    (hne : Near P H g (1/2)) (hi : p ∈ Partition.U P i) (A : Raw K) (d M : ℝ)
    (v : TangentSpace (𝓡 3) p)
    (hi0 : (B i p v).re = 0) (ha : (A p v).re = 0) (hd : Near P H g d)
    (hm : ∀ j, p ∈ Partition.U P j → ‖δ (B j) A (g j) p v‖ ≤ M) :
    ‖patch (B i) (polar P H g i) p v - A p v‖ ≤ 2 * (Partition.cost P p v * d + M) := by
  obtain ⟨hs,hb,hn⟩ := mix_regular hH hg hne hi
  let F : Fam K I := fun j q => H i j q * g j q
  have h : ‖δ (B i) A (mixGauge P H g i) p v‖ ≤ Partition.cost P p v * d + M := by
    refine Partition.mix_estimate P (B i) A F (g i p) d M v ?_
    intro j hj
    obtain ⟨hH',hu,hpar⟩ := hH.regular i j p hi hj
    refine ⟨mul_sm hH' (hg j p hj).1,close hg hd hi hj,?_⟩
    dsimp only [F]
    rw [δ_mul (B i) (B j) A hH' (hg j p hj).1,hpar,zero_mul,zero_add,norm_mul,hu,one_mul]
    exact hm j hj
  have h' := (normalize_bound (B i) A _ hs hn v hi0 ha).trans h
  have hc := (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans h'
  change (1:ℝ)/2 * ‖patch (B i) (polar P H g i) p v - A p v‖ ≤
    Partition.cost P p v * d + M at hc
  linarith only [hc]

/-- Output includes the pointwise estimate for every raw pure comparison,
    usable both on one sample for exactness and for the final L6 comparison. -/
private theorem glue (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ) (h : Read ρ ψ)
    (J : I → FlatConnection K)
    (hJ : ∀ i, B i = readFlat ψ (J i)) (hH : Model P B H)
    (hg : UnitFam P g) (hne : Near P H g (1/2)) :
    ∃ C : FlatConnection K, Patched P B H (polar P H g) (readFlat ψ C) ∧
      ∀ (A : Raw K) (d : ℝ), Near P H g d → ∀ p v M, (A p v).re = 0 →
        (∀ j, p ∈ Partition.U P j → ‖δ (B j) A (g j) p v‖ ≤ M) →
        ‖readFlat ψ C p v - A p v‖ ≤ 2 * (Partition.cost P p v * d + M) := by
  have hρ : ∀ X : Matrix2, X ∈ su2 → ρ (ψ X) = X ∧ (ψ X).re = 0 := by
    rcases h with ⟨_,_,_,_,_,_,_,_,_,hρ,_⟩
    exact hρ
  obtain ⟨flatG,localG,_⟩ := flat_and_exact_germs (K := K) ρ ψ h
  let V := polar P H g
  have hV : UnitFam P V := polar_unit hH hg hne
  choose k hk using Partition.covers P
  let c : Raw K := fun p => patch (B (k p)) (V (k p)) p
  have he (i) (p) (hi : p ∈ Partition.U P i) (v) : c p v = patch (B i) (V i) p v := by
    let j := k p
    obtain ⟨hs,_,hp⟩ := hH.regular j i p (hk p) hi
    refine patch_eq (B j) (B i) (H j i) (V j) (V i) hs
      (hV i p hi).1 (hV j p (hk p)).2 (hV i p hi).2 ?_ v (hp v)
    filter_upwards [(Partition.isOpen P j).mem_nhds (hk p),(Partition.isOpen P i).mem_nhds hi] with q hj hq
    exact polar_comp hH g hj hq
  have hloc (p) : ∃ C : FlatConnection K, ∀ᶠ q in 𝓝 p, ∀ v, readFlat ψ C q v = c q v := by
    let i := k p
    have hU := (Partition.isOpen P i).mem_nhds (hk p)
    obtain ⟨C,hC⟩ := localG (J i) (V i) p
      (Filter.eventually_of_mem hU (fun q hq => hV i q hq))
    refine ⟨C, ?_⟩
    filter_upwards [hU,hC] with q hq hc
    intro v
    rw [he i q hq v,hJ i]
    exact hc v
  obtain ⟨C,hC⟩ := flatG c hloc
  change readFlat ψ C = c at hC
  refine ⟨C,⟨hV,fun i j p hi hj => polar_comp hH g hi hj,?_⟩,?_⟩
  · intro i p hi v
    change δ (B i) (readFlat ψ C) (V i) p v = 0
    unfold δ
    rw [hC,he i p hi v]
    exact δ_patch _ (hV i p hi).2 v
  · intro A d hd p v M ha hm
    have hi0 : (B (k p) p v).re = 0 := by
      rw [hJ]
      exact (hρ _ ((J (k p)).val.property.1 p v)).2
    rw [hC]
    exact polar_bound hH hg hne (hk p) A d M v hi0 ha hd hm

private structure Jump (P : Partition K I) (B : I → Raw K) (H X : Pair K I) : Prop where
  regular : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j →
    Smooth (X i j) p ∧ (X i j p).re = 0 ∧ ∀ v, D (B i) (X i j) p v = 0
  comp : ∀ i j k p, p ∈ Partition.U P i → p ∈ Partition.U P j → p ∈ Partition.U P k →
    X i j p + spin (H i j p) (X j k p) = X i k p

private structure Split (P : Partition K I) (B : I → Raw K) (H X : Pair K I) (b : Fam K I) : Prop where
  regular : ∀ i p, p ∈ Partition.U P i →
    Smooth (b i) p ∧ (b i p).re = 0 ∧ ∀ v, D (B i) (b i) p v = 0
  comp : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j →
    b i p - spin (H i j p) (b j p) = X i j p

variable {X : Pair K I} {V : Fam K I}

private theorem avg_regular (hX : Jump P B H X)
    (hi : p ∈ Partition.U P i) : Smooth (Partition.mix P (X i)) p ∧ (Partition.mix P (X i) p).re = 0 := by
  have hmix := partition_covariant_bound (Partition.U P) (Partition.χ P) (Partition.isOpen P) (Partition.covers P)
    (Partition.sm P) (Partition.nn P) (Partition.mass P) (Partition.supported P) p (B i) (B i) (X i) 0
  exact ⟨(hmix.1 (fun j hj => (hX.regular i j p hi hj).1)).1,
    Partition.mix_pure P (X i) (fun j hj => (hX.regular i j p hi hj).2.1)⟩

private theorem avg_jump (hX : Jump P B H X) (hi : p ∈ Partition.U P i) (hj : p ∈ Partition.U P j) :
    Partition.mix P (X i) p = X i j p + spin (H i j p) (Partition.mix P (X j) p) := by
  obtain ⟨L,hL⟩ := spinL (H i j p)
  rw [← hL]
  exact Partition.mix_affine P (X i) (X j) (X i j p) L (fun k hk => by rw [hL,hX.comp i j k p hi hj hk])

private theorem avg_diff (hH : Model P B H) (hX : Jump P B H X)
    (hi : p ∈ Partition.U P i) (hj : p ∈ Partition.U P j) (v : TangentSpace (𝓡 3) p) :
    D (B i) (Partition.mix P (X i)) p v = spin (H i j p) (D (B j) (Partition.mix P (X j)) p v) := by
  have hU : ∀ᶠ q in 𝓝 p, q ∈ Partition.U P i ∧ q ∈ Partition.U P j := by
    filter_upwards [(Partition.isOpen P i).mem_nhds hi,(Partition.isOpen P j).mem_nhds hj] with q hq hr
    exact ⟨hq,hr⟩
  let F := fun q => spin (H i j q) (Partition.mix P (X j) q)
  have he : F =ᶠ[𝓝 p] fun q => Partition.mix P (X i) q - X i j q := by
    filter_upwards [hU] with q hq
    dsimp only [F]
    rw [avg_jump hX hq.1 hq.2,add_sub_cancel_left]
  have hv : ∀ᶠ q in 𝓝 p, ‖H i j q‖ = 1 :=
    hU.mono fun q hq => (hH.regular i j q hq.1 hq.2).2.1
  obtain ⟨hs,_,hp⟩ := hH.regular i j p hi hj
  have hd := spin_grad (B i) (B j) hs (avg_regular hX hj).1 hv v (hp v)
  have h0 : δ (B i) (B i) (X i j) p v = 0 := (hX.regular i j p hi hj).2.2 v
  have hr := δ_germ (B i) (B i) he v
  rw [δ_sub _ _ (avg_regular hX hi).1 (hX.regular i j p hi hj).1,h0,sub_zero] at hr
  exact hr.symm.trans hd

private theorem avg_bound (hX : Jump P B H X)
    (R : ℝ) (hr : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ R)
    (hi : p ∈ Partition.U P i) (v : TangentSpace (𝓡 3) p) :
    ‖D (B i) (Partition.mix P (X i)) p v‖ ≤ Partition.cost P p v * R := by
  have h (j) (hj : p ∈ Partition.U P j) : Smooth (X i j) p ∧ ‖X i j p - 0‖ ≤ R ∧
      ‖δ (B i) (B i) (X i j) p v‖ ≤ 0 := by
    obtain ⟨hs,_,hp⟩ := hX.regular i j p hi hj
    refine ⟨hs,by simpa only [sub_zero] using hr i j p hi hj,?_⟩
    change ‖D (B i) (X i j) p v‖ ≤ 0
    exact ((congrArg (fun y : ℍ => ‖y‖) (hp v)).trans norm_zero).le
  exact (Partition.mix_estimate P (B i) (B i) (X i) 0 R 0 v h).trans (add_zero _).le

private theorem split_jump (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ)
    (h : Read ρ ψ) (ν : ℕ) (C : FlatConnection K) (hex : BoundedExact ν C)
    (hH : Model P B H) (hV : Patched P B H V (readFlat ψ C)) (hX : Jump P B H X)
    (R Q : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hr : ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ R)
    (hq : ∀ p k, Partition.cost P p (patchedConeFrame K (ν : ℝ) 1 p k) ≤ Q) :
    ∃ b : Fam K I, Split P B H X b := by
  choose k hk using Partition.covers P
  let F := fun i => Partition.mix P (X i)
  let u : Raw K := fun p v => spin (star (V (k p) p)) (D (B (k p)) (F (k p)) p v)
  have he (i) (p) (hi : p ∈ Partition.U P i) (v) :
      u p v = spin (star (V i p)) (D (B i) (F i) p v) := by
    have hu := (hH.regular (k p) i p (hk p) hi).2.1
    dsimp only [u,F]
    rw [hV.comp (k p) i p (hk p) hi,avg_diff hH hX (hk p) hi,star_mul,spin_mul,unspin hu]
  have hb (p) (a) : ‖u p (patchedConeFrame K (ν : ℝ) 1 p a)‖ ≤ Q * R := by
    have hu : ‖star (V (k p) p)‖ = 1 := by rw [norm_star,(hV.unit (k p) p (hk p)).2]
    dsimp only [u]
    rw [spin_norm hu]
    exact (avg_bound hX R hr (hk p) _).trans (mul_le_mul_of_nonneg_right (hq p a) hR)
  have hloc (p) : ∃ Z : Complement K → ℍ, ∀ᶠ q in 𝓝 p,
      Smooth Z q ∧ (Z q).re = 0 ∧ ∀ v, D (readFlat ψ C) Z q v = u q v := by
    let i := k p
    refine ⟨fun q => spin (star (V i q)) (F i q),?_⟩
    filter_upwards [(Partition.isOpen P i).mem_nhds (hk p)] with q hq
    obtain ⟨hs,hn⟩ := hV.unit i q hq
    obtain ⟨ht,h0⟩ := avg_regular hX hq
    have hn' : ‖star (V i q)‖ = 1 := by rw [norm_star,hn]
    refine ⟨spin_sm (star_sm hs) ht,(spin_re hn' _).trans h0,?_⟩
    have hv : ∀ᶠ y in 𝓝 q, ‖V i y‖ = 1 :=
      Filter.eventually_of_mem ((Partition.isOpen P i).mem_nhds hq) (fun y hy => (hV.unit i y hy).2)
    intro v
    rw [he i q hq v]
    exact inv_spin_grad (B i) (readFlat ψ C) hs ht hv v (hV.flat i q hq v)
  have exactG := (flat_and_exact_germs (K := K) ρ ψ h).2.2
  obtain ⟨Y,hY,hY0,hDY⟩ := exactG ν C hex u (Q*R) (mul_nonneg hQ hR) hb hloc
  change D (readFlat ψ C) Y = u at hDY
  let b : Fam K I := fun i q => F i q - spin (V i q) (Y q)
  refine ⟨b,⟨?_,?_⟩⟩
  · intro i p hi
    obtain ⟨hs,hn⟩ := hV.unit i p hi
    obtain ⟨ht,h0⟩ := avg_regular hX hi
    have hw := spin_sm hs (hY p)
    have hs' : ContDiff ℝ ∞ (fun z : ℍ × ℍ => z.1 - z.2) := contDiff_fst.sub contDiff_snd
    refine ⟨hs'.contMDiff.contMDiffAt.comp p (ht.prodMk_space hw),?_,?_⟩
    · dsimp only [b,F]
      rw [Quaternion.re_sub,h0,spin_re hn,hY0,sub_zero]
    · intro v
      have hv : ∀ᶠ q in 𝓝 p, ‖V i q‖ = 1 :=
        Filter.eventually_of_mem ((Partition.isOpen P i).mem_nhds hi) (fun q hq => (hV.unit i q hq).2)
      change δ (B i) (B i) (fun q => Partition.mix P (X i) q - spin (V i q) (Y q)) p v = 0
      rw [δ_sub _ _ ht hw]
      change D (B i) (F i) p v - D (B i) (fun q => spin (V i q) (Y q)) p v = 0
      rw [spin_grad (B i) (readFlat ψ C) hs (hY p) hv v (hV.flat i p hi v),
        hDY,he i p hi v,spin_un hn,sub_self]
  · intro i j p hi hj
    dsimp only [b,F]
    rw [avg_jump hX hi hj,hV.comp i j p hi hj,spin_mul,spin_sub]
    abel

theorem glue_and_split :
    ∀ {K : Representative} {I : Type u} [Fintype I]
      (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ (J : I → FlatConnection K) (B : I → Raw K) (H : I → I → Complement K → ℍ)
      (P : Partition K I) (g : I → Complement K → ℍ),
    (∀ i, B i = readFlat ψ (J i)) →
    (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j →
      Smooth (H i j) p ∧ ‖H i j p‖ = 1 ∧ ∀ v, δ (B i) (B j) (H i j) p v = 0) →
    (∀ i j k p, p ∈ Partition.U P i → p ∈ Partition.U P j → p ∈ Partition.U P k → H i j p * H j k p = H i k p) →
    (∀ i p, p ∈ Partition.U P i → Smooth (g i) p ∧ ‖g i p‖ = 1) →
    (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖g i p * star (g j p) - H i j p‖ ≤ 1/2) →
    let V := fun i q => normalize (Partition.mix P (fun j y => H i j y * g j y) q)
    ∃ C : FlatConnection K,
      (∀ i p, p ∈ Partition.U P i → Smooth (V i) p ∧ ‖V i p‖ = 1) ∧
      (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → V i p = H i j p * V j p) ∧
      (∀ i p, p ∈ Partition.U P i → ∀ v, δ (B i) (readFlat ψ C) (V i) p v = 0) ∧
      (∀ (A : Raw K) (d : ℝ),
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖g i p * star (g j p) - H i j p‖ ≤ d) →
        ∀ p v M, (A p v).re = 0 →
        (∀ j, p ∈ Partition.U P j → ‖δ (B j) A (g j) p v‖ ≤ M) →
        ‖readFlat ψ C p v - A p v‖ ≤ 2 * (Partition.cost P p v * d + M)) ∧
      ∀ ν : ℕ, BoundedExact ν C →
      ∀ X : I → I → Complement K → ℍ,
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j →
          Smooth (X i j) p ∧ (X i j p).re = 0 ∧ ∀ v, D (B i) (X i j) p v = 0) →
        (∀ i j k p, p ∈ Partition.U P i → p ∈ Partition.U P j → p ∈ Partition.U P k →
          X i j p + spin (H i j p) (X j k p) = X i k p) →
      ∀ R Q : ℝ, 0 ≤ R → 0 ≤ Q →
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ R) →
        (∀ p k, Partition.cost P p (patchedConeFrame K (ν : ℝ) 1 p k) ≤ Q) →
        ∃ b : I → Complement K → ℍ,
          (∀ i p, p ∈ Partition.U P i →
            Smooth (b i) p ∧ (b i p).re = 0 ∧ ∀ v, D (B i) (b i) p v = 0) ∧
          ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → b i p - spin (H i j p) (b j p) = X i j p := by
  intro K I inst ρ ψ h J B H P g hJ hreg hcomp hg hne V
  have hH : Model P B H := ⟨hreg,hcomp⟩
  obtain ⟨C,hV,hest⟩ := glue ρ ψ h J hJ hH hg hne
  refine ⟨C,hV.unit,hV.comp,hV.flat,hest,?_⟩
  intro ν hex X hx hcx R Q hR hQ hr hq
  have hX : Jump P B H X := ⟨hx,hcx⟩
  obtain ⟨b,hb⟩ := split_jump ρ ψ h ν C hex hH hV hX R Q hR hQ hr hq
  exact ⟨b,hb.regular,hb.comp⟩

private theorem checkedExpected :
  ∀ {K : Representative} {I : Type u} [Fintype I]
      (ρ : ℍ →L[ℝ] Matrix2) (ψ : Matrix2 →L[ℝ] ℍ), Read ρ ψ →
    ∀ (J : I → FlatConnection K) (B : I → Raw K) (H : I → I → Complement K → ℍ)
      (P : Partition K I) (g : I → Complement K → ℍ),
    (∀ i, B i = readFlat ψ (J i)) →
    (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j →
      Smooth (H i j) p ∧ ‖H i j p‖ = 1 ∧ ∀ v, δ (B i) (B j) (H i j) p v = 0) →
    (∀ i j k p, p ∈ Partition.U P i → p ∈ Partition.U P j → p ∈ Partition.U P k → H i j p * H j k p = H i k p) →
    (∀ i p, p ∈ Partition.U P i → Smooth (g i) p ∧ ‖g i p‖ = 1) →
    (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖g i p * star (g j p) - H i j p‖ ≤ 1/2) →
    let V := fun i q => normalize (Partition.mix P (fun j y => H i j y * g j y) q)
    ∃ C : FlatConnection K,
      (∀ i p, p ∈ Partition.U P i → Smooth (V i) p ∧ ‖V i p‖ = 1) ∧
      (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → V i p = H i j p * V j p) ∧
      (∀ i p, p ∈ Partition.U P i → ∀ v, δ (B i) (readFlat ψ C) (V i) p v = 0) ∧
      (∀ (A : Raw K) (d : ℝ),
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖g i p * star (g j p) - H i j p‖ ≤ d) →
        ∀ p v M, (A p v).re = 0 →
        (∀ j, p ∈ Partition.U P j → ‖δ (B j) A (g j) p v‖ ≤ M) →
        ‖readFlat ψ C p v - A p v‖ ≤ 2 * (Partition.cost P p v * d + M)) ∧
      ∀ ν : ℕ, BoundedExact ν C →
      ∀ X : I → I → Complement K → ℍ,
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j →
          Smooth (X i j) p ∧ (X i j p).re = 0 ∧ ∀ v, D (B i) (X i j) p v = 0) →
        (∀ i j k p, p ∈ Partition.U P i → p ∈ Partition.U P j → p ∈ Partition.U P k →
          X i j p + spin (H i j p) (X j k p) = X i k p) →
      ∀ R Q : ℝ, 0 ≤ R → 0 ≤ Q →
        (∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → ‖X i j p‖ ≤ R) →
        (∀ p k, Partition.cost P p (patchedConeFrame K (ν : ℝ) 1 p k) ≤ Q) →
        ∃ b : I → Complement K → ℍ,
          (∀ i p, p ∈ Partition.U P i →
            Smooth (b i) p ∧ (b i p).re = 0 ∧ ∀ v, D (B i) (b i) p v = 0) ∧
          ∀ i j p, p ∈ Partition.U P i → p ∈ Partition.U P j → b i p - spin (H i j p) (b j p) = X i j p := glue_and_split.{u}

end KnotHolonomy.ProofExecution20261113.OriginalTheSamePolarPatchIsFlatAndSplitsTheParallelJump
