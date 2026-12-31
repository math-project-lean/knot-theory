import KnotHolonomy.ProofExecution20261113.OriginalTheSamePhysicalGaugeTransitionHasEveryStrongLocalRowInBothActualCoulombFrames
import KnotHolonomy.ProofExecution20261113.OriginalOneSmoothMatrixTransportReadsAllTheFramesAndEveryCommutator

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxRecDepth 159000
set_option synthInstance.maxHeartbeats 5000000
set_option synthInstance.maxSize 8100
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 780000000

open Set Filter MeasureTheory
open scoped _root_.Topology Matrix Matrix.Norms.Elementwise InnerProductSpace ContDiff Classical
open KnotHolonomy.Analysis.SU2AngularConnection (Matrix2)
open KnotHolonomy.ProofExecution20261113
open OriginalFiniteDimensionalGaugeReadingsKeepEveryStrongLocalWordUnderTheActualSmoothProducts
open OriginalTheActualMatrixTransitionEquationGivesAllFourStrongOrdersWithoutAnyNewSubsequence
open OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization
open OriginalEverySmoothOverlapTransfersAllStrongLocalWordsOnExactlyTheSameSequence
open private fixedRead from
  KnotHolonomy.ProofExecution20261113.OriginalTheLocalStrongMatrixAlgebraKeepsOneMoreDerivativeThroughPositiveNormalization

local notation "X" => EuclideanSpace ℝ (Fin 4)
private abbrev actualMatrixOperatorGroup : NormedAddCommGroup (Matrix2 →L[ℝ] Matrix2) :=
  ContinuousLinearMap.toNormedAddCommGroup
attribute [local instance] actualMatrixOperatorGroup

namespace KnotHolonomy.ProofExecution20261113.OriginalOneSmoothOverlapTransportsEveryMatrixRowAndTheSameCoefficientSequence

private def dir (i : Fin 4) : X := EuclideanSpace.single i (1 : ℝ)
private def jac (F : OpenPartialHomeomorph X X) (i j : Fin 4) (z : X) : ℝ :=
  (fderiv ℝ (fun w => F w) z (dir i)).ofLp j

private theorem jac_smooth
    (F : OpenPartialHomeomorph X X) (hF : ContDiffOn ℝ ∞ F F.source)
    (i j : Fin 4) : ContDiffOn ℝ ∞ (jac F i j) F.source := by
  have hd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun w => F w) z (dir i)) F.source :=
    (hF.fderiv_of_isOpen F.open_source (m := ∞) (by simp)).clm_apply contDiffOn_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hd

private theorem rows_chain {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : OpenPartialHomeomorph X X) (g : X → E)
    (x : X) (i : Fin 4) (hF : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ g (F x)) :
    fderiv ℝ (g ∘ F) x (dir i) =
      ∑ j : Fin 4, jac F i j x • fderiv ℝ g (F x) (dir j) := by
  let v := fderiv ℝ (fun w => F w) x (dir i)
  have hv : (∑ j : Fin 4, jac F i j x • dir j) = v := by
    simpa only [v, jac, dir, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  rw [fderiv_comp x hg hF]
  change fderiv ℝ g (F x) v = _
  exact (congrArg (fderiv ℝ g (F x)) hv.symm).trans (by simp only [map_sum, map_smul])

private theorem pull_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : OpenPartialHomeomorph X X)
    (hF : ContDiffOn ℝ ∞ F F.source) (hi : ContDiffOn ℝ ∞ F.symm F.target)
    (x : X) (hx : x ∈ Metric.ball (0 : X) 1) (hxs : x ∈ F.source)
    {k : ℕ} {g : ℕ → X → E} (hg : StrongReadAt k (F x) g) :
    StrongReadAt k x (fun n z => g n (F z)) := by
  intro L
  exact a_smooth_physical_change_of_chart_pulls_back_every_ordered_strong_color_germ_without_extraction
    F hF hi x hx hxs k _ (hg L)

private theorem weighted_read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : OpenPartialHomeomorph X X)
    (hF : ContDiffOn ℝ ∞ F F.source) (hi : ContDiffOn ℝ ∞ F.symm F.target)
    (x : X) (hx : x ∈ Metric.ball (0 : X) 1) (hxs : x ∈ F.source)
    (k : ℕ) (g : Fin 4 → ℕ → X → E) (hg : ∀ j, StrongReadAt k (F x) (g j))
    (i : Fin 4) :
    StrongReadAt k x (fun n z => ∑ j : Fin 4, jac F i j z • g j n (F z)) := by
  obtain ⟨_, _, _, hsum, hp⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      k x hx
  refine hsum (fun (j : Fin 4) n z => jac F i j z • g j n (F z)) ?_
  intro j
  let T : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  exact hp _ _ univ (fun _ => T)
    (fixedRead hx k _ F.open_source hxs (jac_smooth F hF i j))
    (pull_read F hF hi x hx hxs (hg j)) isOpen_univ (mem_univ _) contDiffOn_const

private theorem pull_rows {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (F : OpenPartialHomeomorph X X)
    (hF : ContDiffOn ℝ ∞ F F.source) (hi : ContDiffOn ℝ ∞ F.symm F.target)
    (x : X) (hx : x ∈ Metric.ball (0 : X) 1) (hxs : x ∈ F.source)
    (k : ℕ) (g : ℕ → X → E) (hg : StrongWithRowsAt k (F x) g) :
    StrongWithRowsAt k x (fun n z => g n (F z)) := by
  obtain ⟨⟨U, hu, hux, hc⟩, hg', hd⟩ := hg
  let O := F.source ∩ F ⁻¹' U
  have ho : IsOpen O := hF.continuousOn.isOpen_inter_preimage F.open_source hu
  have hxo : x ∈ O := ⟨hxs, hux⟩
  have hmap : MapsTo F O U := fun _ hz => hz.2
  have hF' : ContDiffOn ℝ 1 F O :=
    (hF.mono (show O ⊆ F.source from inter_subset_left)).of_le (by simp)
  refine ⟨⟨O, ho, hxo, fun n => (hc n).comp hF' hmap⟩, pull_read F hF hi x hx hxs hg', ?_⟩
  intro i
  have h := weighted_read F hF hi x hx hxs k
    (fun j n z => fderiv ℝ (g n) z (dir j)) hd i
  obtain ⟨he, _⟩ := local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
    k x hx
  refine he _ _ h ?_
  filter_upwards [ho.mem_nhds hxo] with z hz
  intro n
  have hfd := (hF'.differentiableOn one_ne_zero z hz).differentiableAt (ho.mem_nhds hz)
  have hgd := ((hc n).differentiableOn one_ne_zero (F z) (hmap hz)).differentiableAt
    (hu.mem_nhds (hmap hz))
  exact (rows_chain F (g n) z i hfd hgd).symm

/-- Pulling back the raw or normalized local matrix involves no extraction. -/
private theorem matrix_pull_rows
    (F : OpenPartialHomeomorph X X)
    (hF : ContDiffOn ℝ ∞ F F.source) (hi : ContDiffOn ℝ ∞ F.symm F.target)
    (x : X) (hx : x ∈ Metric.ball (0 : X) 1) (hxs : x ∈ F.source)
    (T : X → Matrix2 →L[ℝ] Matrix2) (hT : ContDiffOn ℝ ∞ T F.source)
    (g : X → Matrix2) (hg : StrongWithRowsAt 3 (F x) (fun _ => g)) :
    StrongWithRowsAt 3 x (fun _ z => T z (g (F z))) := by
  obtain ⟨_, hfix, _, hp, _⟩ :=
    the_actual_classical_rows_keep_their_strong_order_under_sums_products_and_inverse_square_root
      3 x hx
  let ev : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) →L[ℝ] Matrix2 :=
    ContinuousLinearMap.apply ℝ Matrix2
  exact hp _ _ ev (pull_rows F hF hi x hx hxs 3 (fun _ => g) hg)
    (hfix T F.source F.open_source hxs hT)

/-- The coefficient is a one-form. The reference term is added after transport. -/
private theorem matrix_pull_coefficients
    (F : OpenPartialHomeomorph X X)
    (hF : ContDiffOn ℝ ∞ F F.source) (hi : ContDiffOn ℝ ∞ F.symm F.target)
    (x : X) (hx : x ∈ Metric.ball (0 : X) 1) (hxs : x ∈ F.source)
    (T : X → Matrix2 →L[ℝ] Matrix2) (hT : ContDiffOn ℝ ∞ T F.source)
    (b : Fin 4 → X → Matrix2) (hb : ∀ i, ContDiffOn ℝ ∞ (b i) F.source)
    (c : Fin 4 → ℕ → X → Matrix2) (hc : ∀ j, StrongReadAt 3 (F x) (c j)) (i : Fin 4) :
    StrongReadAt 3 x (fun n z => T z
      (∑ j : Fin 4, (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
        c j n (F z)) + b i z) := by
  obtain ⟨_, _, hmap, _, hp⟩ :=
    local_strong_words_tested_by_linear_readings_allow_sums_and_every_smooth_bilinear_observation
      3 x hx
  let ev : Matrix2 →L[ℝ] (Matrix2 →L[ℝ] Matrix2) →L[ℝ] Matrix2 :=
    ContinuousLinearMap.apply ℝ Matrix2
  have ht : StrongReadAt 3 x (fun n z =>
      T z (∑ j : Fin 4, jac F i j z • c j n (F z))) :=
    hp _ _ univ (fun _ => ev) (weighted_read F hF hi x hx hxs 3 c hc i)
      (fixedRead hx 3 T F.open_source hxs hT) isOpen_univ (mem_univ _) contDiffOn_const
  have hpair :=
    (local_matrix_readings_gain_every_order_from_the_actual_first_derivatives_and_the_same_coefficients
      3 x hx).2.1 _ _ ht (fixedRead hx 3 (b i) F.open_source hxs (hb i))
  exact hmap (ContinuousLinearMap.fst ℝ Matrix2 Matrix2 +
    ContinuousLinearMap.snd ℝ Matrix2 Matrix2) _ hpair

private theorem weighted_equation (D A C : Fin 4 → Matrix2)
    (u : Matrix2) (s : Fin 4 → ℝ)
    (h : ∀ j, D j + C j * u = u * A j) :
    (∑ j, s j • D j) = u * (∑ j, s j • A j) - (∑ j, s j • C j) * u := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, eq_sub_of_add_eq (h j)]

private theorem extend_rows
    (F : OpenPartialHomeomorph X X) (hF : ContDiffOn ℝ ∞ F F.source)
    (T : X → Matrix2 →L[ℝ] Matrix2) (hT : ContDiffOn ℝ ∞ T F.source)
    (O : Set X) (ho : IsOpen O) (hos : O ⊆ F.source)
    (b A a : Fin 4 → X → Matrix2)
    (hb : ∀ i, ContinuousOn (b i) O) (hA : ∀ i, ContinuousOn (A i) O)
    (ha : ∀ j, ContinuousOn (a j) (F '' O))
    (hm : ∀ᵐ z ∂volume.restrict O, ∀ M N, T z (M*N) = T z M * T z N)
    (hd : ∀ᵐ z ∂volume.restrict O, ∀ i M,
      fderiv ℝ T z (dir i) M = T z M * b i z - b i z * T z M)
    (he : ∀ᵐ z ∂volume.restrict O, ∀ i,
      A i z = T z (∑ j, jac F i j z • a j (F z)) + b i z) :
    ∀ z ∈ O,
      (∀ M N, T z (M*N) = T z M * T z N) ∧
      (∀ i M, fderiv ℝ T z (dir i) M = T z M * b i z - b i z * T z M) ∧
      ∀ i, A i z = T z (∑ j, jac F i j z • a j (F z)) + b i z := by
  have hreg : O ⊆ closure (interior O) := by
    rw [ho.interior_eq]
    exact subset_closure
  have ht := hT.continuousOn.mono hos
  have hread (M : Matrix2) : ContinuousOn (fun z => T z M) O :=
    ht.clm_apply continuousOn_const
  intro z hz
  refine ⟨?_, ?_, ?_⟩
  · intro M N
    have heq : (fun w => T w (M*N)) =ᵐ[volume.restrict O] (fun w => T w M * T w N) :=
      hm.mono fun _ h => h M N
    exact Measure.eqOn_of_ae_eq heq
      (hread (M*N)) ((hread M).mul (hread N)) hreg hz
  · intro i M
    have hder : ContinuousOn (fun w => fderiv ℝ T w (dir i) M) O :=
      ((hT.continuousOn_fderiv_of_isOpen F.open_source (by simp)).clm_apply
        continuousOn_const).clm_apply continuousOn_const |>.mono hos
    have heq : (fun w => fderiv ℝ T w (dir i) M) =ᵐ[volume.restrict O]
        (fun w => T w M * b i w - b i w * T w M) :=
      hd.mono fun _ h => h i M
    exact Measure.eqOn_of_ae_eq heq hder
      (((hread M).mul (hb i)).sub ((hb i).mul (hread M))) hreg hz
  · intro i
    have hs : ContinuousOn (fun w => ∑ j, jac F i j w • a j (F w)) O := by
      refine continuousOn_finsetSum _ fun j _ => ?_
      exact ((jac_smooth F hF i j).continuousOn.mono hos).smul
        ((ha j).comp (hF.continuousOn.mono hos) (mapsTo_image F O))
    have heq : A i =ᵐ[volume.restrict O]
        (fun w => T w (∑ j, jac F i j w • a j (F w)) + b i w) :=
      he.mono fun _ h => h i
    exact Measure.eqOn_of_ae_eq heq (hA i)
      ((ht.clm_apply hs).add (hb i)) hreg hz

/-- The source connection needs no continuity hypothesis in this calculation.
Only the two continuous representatives of the original input are used to pass
from the almost-everywhere affine identity to the derivative at the axis. -/
private theorem matrix_pull_equation
    (F : OpenPartialHomeomorph X X) (hF : ContDiffOn ℝ ∞ F F.source)
    (T : X → Matrix2 →L[ℝ] Matrix2) (hT : ContDiffOn ℝ ∞ T F.source)
    (O : Set X) (ho : IsOpen O) (hos : O ⊆ F.source)
    (b A a c : Fin 4 → X → Matrix2) (g : X → Matrix2)
    (hb : ∀ i, ContinuousOn (b i) O) (hA : ∀ i, ContinuousOn (A i) O)
    (ha : ∀ j, ContinuousOn (a j) (F '' O))
    (hm : ∀ᵐ z ∂volume.restrict O, ∀ M N, T z (M*N) = T z M * T z N)
    (hd : ∀ᵐ z ∂volume.restrict O, ∀ i M,
      fderiv ℝ T z (EuclideanSpace.single i (1 : ℝ)) M = T z M * b i z - b i z * T z M)
    (he : ∀ᵐ z ∂volume.restrict O, ∀ i,
      A i z = T z (∑ j, (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
        a j (F z)) + b i z)
    (x : X) (hx : x ∈ O) (hg : DifferentiableAt ℝ g (F x))
    (heq : ∀ j, fderiv ℝ g (F x) (EuclideanSpace.single j (1 : ℝ)) +
      c j (F x) * g (F x) = g (F x) * a j (F x)) :
    ∀ i, fderiv ℝ (fun z => T z (g (F z))) x (EuclideanSpace.single i (1 : ℝ)) +
      (T x (∑ j, (fderiv ℝ (fun w => F w) x (EuclideanSpace.single i (1 : ℝ))).ofLp j •
        c j (F x)) + b i x) * T x (g (F x)) = T x (g (F x)) * A i x := by
  obtain ⟨hprod, hder, haff⟩ := extend_rows F hF T hT O ho hos b A a hb hA ha hm hd he x hx
  have hs := hos hx
  have ht := (hT.differentiableOn (by simp) x hs).differentiableAt (F.open_source.mem_nhds hs)
  have hf := (hF.differentiableOn (by simp) x hs).differentiableAt (F.open_source.mem_nhds hs)
  have hcomp : DifferentiableAt ℝ (g ∘ F) x := hg.comp x hf
  intro i
  let p := fun j => jac F i j x
  have hchain : fderiv ℝ (g ∘ F) x (dir i) =
      g (F x) * (∑ j, p j • a j (F x)) - (∑ j, p j • c j (F x)) * g (F x) :=
    (rows_chain F g x i hf hg).trans
      (weighted_equation (fun j => fderiv ℝ g (F x) (dir j)) (fun j => a j (F x))
        (fun j => c j (F x)) (g (F x)) p heq)
  have hdiff : fderiv ℝ (fun z => T z (g (F z))) x =
      (T x).comp (fderiv ℝ (g ∘ F) x) + (fderiv ℝ T x).flip (g (F x)) :=
    (ht.hasFDerivAt.clm_apply hcomp.hasFDerivAt).fderiv
  rw [hdiff]
  change T x (fderiv ℝ (g ∘ F) x (dir i)) + fderiv ℝ T x (dir i) (g (F x)) +
    (T x (∑ j, p j • c j (F x)) + b i x) * T x (g (F x)) = T x (g (F x)) * A i x
  rw [hchain, hder, haff, map_sub, hprod, hprod, add_mul, mul_add]
  dsimp only [p]
  abel

/-- The entire sequence uses one overlap and one affine transport.
The pointwise equation holds on all of the open set, including axis points. -/
theorem one_smooth_overlap_transports_every_matrix_row_and_the_same_coefficient_sequence :
  ∀ (F : OpenPartialHomeomorph X X),
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    ∀ T : X → Matrix2 →L[ℝ] Matrix2, ContDiffOn ℝ ∞ T F.source →
    ∀ O : Set X, IsOpen O → O ⊆ F.source → O ⊆ Metric.ball (0 : X) 1 →
    ∀ b : Fin 4 → X → Matrix2, (∀ i, ContDiffOn ℝ ∞ (b i) F.source) →
    ∀ (g : ℕ → X → Matrix2) (a A c : Fin 4 → ℕ → X → Matrix2),
    (∀ n i, ContinuousOn (A i n) O) →
    (∀ n j, ContinuousOn (a j n) (F '' O)) →
    (∀ᵐ z ∂volume.restrict O, ∀ M N, T z (M*N) = T z M * T z N) →
    (∀ᵐ z ∂volume.restrict O, ∀ i M,
      fderiv ℝ T z (EuclideanSpace.single i (1 : ℝ)) M = T z M * b i z - b i z * T z M) →
    (∀ n, ∀ᵐ z ∂volume.restrict O, ∀ i,
      A i n z = T z (∑ j : Fin 4,
        (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
          a j n (F z)) + b i z) →
    (∀ n, ∀ y ∈ F '' O, StrongWithRowsAt 3 y (fun _ => g n)) →
    (∀ n, ∀ y ∈ F '' O, ∀ j,
      fderiv ℝ (g n) y (EuclideanSpace.single j (1 : ℝ)) +
        c j n y * g n y = g n y * a j n y) →
    (∀ y ∈ F '' O, ∀ j, StrongReadAt 3 y (c j)) →
    let Z := fun n z => T z (g n (F z))
    let d := fun (i : Fin 4) n z => T z (∑ j : Fin 4,
      (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
        c j n (F z)) + b i z
    (∀ n, ∀ x ∈ O, StrongWithRowsAt 3 x (fun _ => Z n)) ∧
    (∀ x ∈ O, ∀ i, StrongReadAt 3 x (d i)) ∧
    ∀ n, ∀ x ∈ O, ∀ i, fderiv ℝ (Z n) x (EuclideanSpace.single i (1 : ℝ)) +
      d i n x * Z n x = Z n x * A i n x := by
  intro F hF hi T hT O ho hos hball b hb g a A c hA ha hm hd he hg heq hc Z d
  have him (x : X) (hx : x ∈ O) : F x ∈ F '' O := ⟨x, hx, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n x hx
    exact matrix_pull_rows F hF hi x (hball hx) (hos hx) T hT (g n) (hg n _ (him x hx))
  · intro x hx i
    exact matrix_pull_coefficients F hF hi x (hball hx) (hos hx) T hT b hb c
      (hc _ (him x hx)) i
  · intro n x hx
    obtain ⟨U, hu, hux, hreg⟩ := (hg n _ (him x hx)).1
    have hgn : DifferentiableAt ℝ (g n) (F x) :=
      ((hreg 0).differentiableOn one_ne_zero _ hux).differentiableAt (hu.mem_nhds hux)
    exact matrix_pull_equation F hF T hT O ho hos b (fun i => A i n) (fun j => a j n)
      (fun j => c j n) (g n) (fun i => (hb i).continuousOn.mono hos)
      (hA n) (ha n) hm hd (he n) x hx hgn (heq n _ (him x hx))

private theorem checkedExpected :
  ∀ (F : OpenPartialHomeomorph X X),
    ContDiffOn ℝ ∞ F F.source → ContDiffOn ℝ ∞ F.symm F.target →
    ∀ T : X → Matrix2 →L[ℝ] Matrix2, ContDiffOn ℝ ∞ T F.source →
    ∀ O : Set X, IsOpen O → O ⊆ F.source → O ⊆ Metric.ball (0 : X) 1 →
    ∀ b : Fin 4 → X → Matrix2, (∀ i, ContDiffOn ℝ ∞ (b i) F.source) →
    ∀ (g : ℕ → X → Matrix2) (a A c : Fin 4 → ℕ → X → Matrix2),
    (∀ n i, ContinuousOn (A i n) O) →
    (∀ n j, ContinuousOn (a j n) (F '' O)) →
    (∀ᵐ z ∂volume.restrict O, ∀ M N, T z (M*N) = T z M * T z N) →
    (∀ᵐ z ∂volume.restrict O, ∀ i M,
      fderiv ℝ T z (EuclideanSpace.single i (1 : ℝ)) M = T z M * b i z - b i z * T z M) →
    (∀ n, ∀ᵐ z ∂volume.restrict O, ∀ i,
      A i n z = T z (∑ j : Fin 4,
        (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
          a j n (F z)) + b i z) →
    (∀ n, ∀ y ∈ F '' O, StrongWithRowsAt 3 y (fun _ => g n)) →
    (∀ n, ∀ y ∈ F '' O, ∀ j,
      fderiv ℝ (g n) y (EuclideanSpace.single j (1 : ℝ)) +
        c j n y * g n y = g n y * a j n y) →
    (∀ y ∈ F '' O, ∀ j, StrongReadAt 3 y (c j)) →
    let Z := fun n z => T z (g n (F z))
    let d := fun (i : Fin 4) n z => T z (∑ j : Fin 4,
      (fderiv ℝ (fun w => F w) z (EuclideanSpace.single i (1 : ℝ))).ofLp j •
        c j n (F z)) + b i z
    (∀ n, ∀ x ∈ O, StrongWithRowsAt 3 x (fun _ => Z n)) ∧
    (∀ x ∈ O, ∀ i, StrongReadAt 3 x (d i)) ∧
    ∀ n, ∀ x ∈ O, ∀ i, fderiv ℝ (Z n) x (EuclideanSpace.single i (1 : ℝ)) +
      d i n x * Z n x = Z n x * A i n x := one_smooth_overlap_transports_every_matrix_row_and_the_same_coefficient_sequence

end KnotHolonomy.ProofExecution20261113.OriginalOneSmoothOverlapTransportsEveryMatrixRowAndTheSameCoefficientSequence
