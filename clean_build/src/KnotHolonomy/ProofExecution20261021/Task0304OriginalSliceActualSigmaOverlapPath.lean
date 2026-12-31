import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualCompactSigmaPhysicalCover
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.PathConnected

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaOverlapPath
open Set Function _root_.Topology Manifold IsManifold
open KnotHolonomy.Geometry
open SurfaceGenus SurfaceLocalGeometry SurfaceRelativeMorse SurfaceRegularSublevelAtlas
open SurfaceBoundaryAtlas SurfaceOuterCollarField SurfaceOuterCollar
open SurfaceNativeDiskRecognition
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Family.DoubleTwistSeifertPositiveBandSurface
open KnotHolonomy.Dots.SharedGeometry
open Task0304PhysicalCompactSeifertBundle
open Task0304OriginalSliceGloballyCapturedUnionNegativeSeam
open Task0304OriginalSurfacePositiveRoundingHalfChartConnection
open Task0304OriginalRetainedSurfaceImagesDisjoint
open Task0304OriginalSliceGloballyCapturedUnionBothSeams
open Task0304OriginalSliceActualCompactSigmaPhysicalCover

theorem original_slice_actual_compact_sigma_physical_overlap
    (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
    (w : ClassicalSliceWitness.{u} (targetKnot m)) : by
  exact (
      let SF := physicalPositiveSurface m hm
      let FF := physicalPositiveSeifertSurface m hm
      let fF := initialRelativeFunction (S := SF.core.carrier)
      let bcF := core_boundary_conditions SF.core
      let fS := initialRelativeFunction (S := w.surface.core.carrier)
      let bcS := core_boundary_conditions w.surface.core
      ∃ (Kprime : Representative) (v : ProperSliceSurface w.surface Kprime)
        (e : Circle ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ Circle),
        (∀ z : Circle, v.embedding (w.surface.boundary.map (e z)) =
          (OrientedSphereChart.embedding (finalBoundary m hm z) : E4)) ∧
        ∃ B : Circle → Module.Basis (Fin 4) ℝ E4,
          (∀ z : Circle,
            let pF := SF.boundary.map z
            let pS := w.surface.boundary.map (e z)
            let WF := normalizedInwardField fF bcF pF
            let WS := normalizedInwardField fS bcS pS
            let N := fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
            let T := deriv (fun r : ℝ =>
              OrientedSphereChart.ambientMap (finalBoundary m hm (z * Circle.exp r))) 0
            let AF := mvfderiv boundaryModel
              (fun p : SF.core.carrier => (FF.embedding p : E4)) pF WF
            let AS := mvfderiv boundaryModel
              (fun p : w.surface.core.carrier => v.embedding p) pS WS
            (B z : Fin 4 → E4) = ![N, T, AF, AS]) ∧
          (∀ i : Fin 4,
            ContMDiff (𝓡 1) 𝓘(ℝ, E4) ∞ (fun z : Circle => B z i)) ∧
          let epsF := collarWidth fF bcF
          let epsS := collarWidth fS bcS
          letI : Fact (0 < epsF) := ⟨(collarWidth_spec fF bcF).1⟩
          letI : Fact (0 < epsS) := ⟨(collarWidth_spec fS bcS).1⟩
          let IF := ↥(Set.Icc (0 : ℝ) epsF)
          let IS := ↥(Set.Icc (0 : ℝ) epsS)
          let zeroF : IF := ⟨0, le_rfl, (collarWidth_spec fF bcF).1.le⟩
          let zeroS : IS := ⟨0, le_rfl, (collarWidth_spec fS bcS).1.le⟩
          let qF : Circle → ↥(boundaryModel.boundary SF.core.carrier) := fun z =>
            ⟨SF.boundary.map z, by
              rw [← SF.boundary.wholeBoundary]
              exact ⟨z, rfl⟩⟩
          let qS : Circle → ↥(boundaryModel.boundary w.surface.core.carrier) := fun z =>
            ⟨w.surface.boundary.map (e z), by
              rw [← w.surface.boundary.wholeBoundary]
              exact ⟨e z, rfl⟩⟩
          let CF : Circle → ℝ → E4 := fun z t =>
            (FF.embedding (curve fF bcF (qF z, t)) : E4)
          let CS : Circle → ℝ → E4 := fun z t =>
            v.embedding (curve fS bcS (qS z, t))
          let q : Circle → E4 := fun z =>
            OrientedSphereChart.ambientMap (finalBoundary m hm z)
          let N : Circle → E4 := fun z =>
            fderiv ℝ OrientedSphereChart.ambientMap (finalBoundary m hm z)
              (positiveUnitNormal m hm (positiveBoundaryCircle m hm z))
          let AF : Circle → E4 := fun z =>
            let pF := SF.boundary.map z
            mvfderiv boundaryModel (fun p : SF.core.carrier => (FF.embedding p : E4))
              pF (normalizedInwardField fF bcF pF)
          let AS : Circle → E4 := fun z =>
            let pS := w.surface.boundary.map (e z)
            mvfderiv boundaryModel (fun p : w.surface.core.carrier => v.embedding p)
              pS (normalizedInwardField fS bcS pS)
          let J : Circle × (ℝ × (IF × IS)) → E4 := fun a =>
            CF a.1 a.2.2.1.val + CS a.1 a.2.2.2.val - q a.1 + a.2.1 • N a.1
          ContMDiff ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
            𝓘(ℝ, E4) ∞ J ∧
          (∀ z : Circle, ∀ tF : IF, J (z, (0, (tF, zeroS))) = CF z tF.val) ∧
          (∀ z : Circle, ∀ tS : IS, J (z, (0, (zeroF, tS))) = CS z tS.val) ∧
          (∀ z : Circle, J (z, (0, (zeroF, zeroS))) = q z) ∧
          (∀ z : Circle,
            HasDerivWithinAt (CF z) (AF z) (Set.Icc 0 epsF) 0 ∧
            HasDerivWithinAt (CS z) (AS z) (Set.Icc 0 epsS) 0) ∧
          ∃ U : Set (Circle × (ℝ × (IF × IS))),
            IsOpen U ∧ (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ U) ∧ Set.InjOn J U ∧
            ∃ δ : ℝ, 0 < δ ∧ δ < epsF ∧ δ < epsS ∧
              let Tδ : Set (Circle × (ℝ × (IF × IS))) :=
                {a | |a.2.1| ≤ δ ∧ a.2.2.1.val ≤ δ ∧ a.2.2.2.val ≤ δ}
              IsCompact Tδ ∧ Tδ ⊆ U ∧
                _root_.Topology.IsEmbedding (fun a : Tδ => J a.val) ∧
                let Aδ : Set (Circle × (ℝ × (IF × IS))) :=
                  {a | |a.2.1| < δ ∧ a.2.2.1.val < δ ∧ a.2.2.2.val < δ}
                IsOpen Aδ ∧
                  (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Aδ) ∧
                  Aδ ⊆ Tδ ∧ _root_.Topology.IsEmbedding (fun a : Aδ => J a.val) ∧
                  ∃ V : Set (Circle × (ℝ × (IF × IS))),
                    IsOpen V ∧
                      (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ V) ∧
                      V ⊆ Aδ ∧
                      (∀ p ∈ V, Function.Bijective
                        (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                          𝓘(ℝ, E4) J p)) ∧
                      let WF : Set SF.core.carrier := {x | 1 - δ < fF x}
                      let WS : Set w.surface.core.carrier := {x | 1 - δ < fS x}
                      ∃ Vg : Set (Circle × (ℝ × (IF × IS))),
                        IsOpen Vg ∧
                          (∀ z : Circle, (z, (0, (zeroF, zeroS))) ∈ Vg) ∧
                          Vg ⊆ V ∧
                          (∀ a ∈ Vg, ∀ x : SF.core.carrier,
                            J a = (FF.embedding x : E4) → x ∈ WF) ∧
                          (∀ a ∈ Vg, ∀ x : w.surface.core.carrier,
                            J a = v.embedding x → x ∈ WS) ∧
                          (∀ p ∈ Vg, Function.Bijective
                            (mfderiv ((𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                              𝓘(ℝ, E4) J p)) ∧
                        ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ τ < epsF ∧ τ < epsS ∧
                          ∃ c : ℝ → ℝ × ℝ,
                            ContDiff ℝ ∞ c ∧
                            Function.Injective c ∧
                            (∀ r : ℝ, 0 ≤ (c r).1 ∧ (c r).1 < τ ∧
                              0 ≤ (c r).2 ∧ (c r).2 < τ) ∧
                            (∀ r : ℝ, 0 < (c r).1 + (c r).2) ∧
                            (∀ r : ℝ, r ≤ -1 → (c r).1 = 0) ∧
                            (∀ r : ℝ, 1 ≤ r → (c r).2 = 0) ∧
                            (∀ r : ℝ, deriv c r ≠ 0) ∧
                            (∀ r : ℝ, (c r).1 = 0 ↔ r ≤ -1) ∧
                            (∀ r : ℝ, (c r).2 = 0 ↔ 1 ≤ r) ∧
                            (∀ r : ℝ, -1 < r → 0 < deriv (fun s : ℝ => (c s).1) r) ∧
                            (∀ r : ℝ, r < 1 → deriv (fun s : ℝ => (c s).2) r < 0) ∧
                            ∃ (cF : ℝ → IF) (cS : ℝ → IS),
                              (∀ r : ℝ, (cF r).val = (c r).1) ∧
                              (∀ r : ℝ, (cS r).val = (c r).2) ∧
                              (∀ (z : Circle) (r u : ℝ), |u| ≤ τ →
                                (z, (u, (cF r, cS r))) ∈ Vg ∧
                                Function.Bijective
                                  (mfderiv ((𝓡 1).prod
                                    ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1))))
                                    𝓘(ℝ, E4) J (z, (u, (cF r, cS r))))) ∧
                              let H : Circle × ℝ → E4 := fun p =>
                                J (p.1, (0, (cF p.2, cS p.2)))
                              ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H ∧
                                Function.Injective H ∧
                                (∀ p : Circle × ℝ,
                                  Function.Injective
                                    (mfderiv ((𝓡 1).prod (𝓘(ℝ)))
                                      𝓘(ℝ, E4) H p)) ∧
                                letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
                                let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
                                let F : A → E4 := fun p => H (p.1, p.2.val)
                                let minusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
                                  ⟨-1, le_rfl, by norm_num⟩
                                let plusEndpoint : ↥(Set.Icc (-1 : ℝ) 1) :=
                                  ⟨1, by norm_num, le_rfl⟩
                                IsCompact (Set.univ : Set A) ∧
                                  ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞ F ∧
                                  _root_.Topology.IsEmbedding F ∧
                                  (∀ p : A, Function.Injective
                                    (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) F p)) ∧
                                  (∀ z : Circle,
                                    F (z, minusEndpoint) = CS z (cS (-1)).val) ∧
                                  (∀ z : Circle,
                                    F (z, plusEndpoint) = CF z (cF 1).val) ∧
                                  0 < (cS (-1)).val ∧ 0 < (cF 1).val ∧
                                  (∀ (z : Circle) (r : ↥(Set.Icc (-1 : ℝ) 1))
                                    (p : w.surface.core.carrier),
                                    F (z, r) = v.embedding p ↔
                                      r.val = -1 ∧
                                      p = curve fS bcS (qS z, (cS (-1)).val)) ∧
                                  (∀ (z : Circle) (r : ↥(Set.Icc (-1 : ℝ) 1))
                                    (p : SF.core.carrier),
                                    F (z, r) = (FF.embedding p : E4) ↔
                                      r.val = 1 ∧
                                      p = curve fF bcF (qF z, (cF 1).val)) ∧
                                  (let aS := (cS (-1)).val
                                   let aF := (cF 1).val
                                   let RF : Set SF.core.carrier := {p | fF p ≤ 1 - aF}
                                   let RS : Set w.surface.core.carrier := {p | fS p ≤ 1 - aS}
                                   let iF : SF.core.carrier → E4 := fun p => (FF.embedding p : E4)
                                   let iS : w.surface.core.carrier → E4 := fun p => v.embedding p
                                   let K : Set E4 := (iF '' RF ∪ Set.range F) ∪ iS '' RS
                                   (∃ eta0 : ℝ, 0 < eta0 ∧ eta0 < aS ∧ eta0 < epsS - aS ∧
                                     let T0 : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta0) eta0, isOpen_Ioo⟩
                                     let U0 : TopologicalSpace.Opens w.surface.core.carrier :=
                                       ⟨{p | |(1 - fS p) - aS| < eta0},
                                         isOpen_lt (((continuous_const.sub fS.contMDiff.continuous).sub continuous_const).abs) continuous_const⟩
                                     ∃ D : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel (Circle × ↥T0) ↥U0 ∞,
                                       (∀ p : Circle × ↥T0, (D p).val = curve fS bcS (qS p.1, aS + p.2.val)) ∧
                                       (∀ p : Circle × ↥T0, fS (D p).val = 1 - (aS + p.2.val)) ∧
                                       (∀ p : Circle × ↥T0, fS (D p).val ≤ 1 - aS ↔ 0 ≤ p.2.val) ∧
                                       ∃ (eta : ℝ) (heta : 0 < eta) (hetaeta0 : eta < eta0),
                                         ∃ V : TopologicalSpace.Opens ℝ, (-1 : ℝ) ∈ V ∧
                                           (V : Set ℝ) ⊆ Set.Ioo (-2 : ℝ) 0 ∧
                                           let T : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-eta) eta, isOpen_Ioo⟩
                                           ∃ rho : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥T ↥V ∞,
                                             (rho ⟨0, by constructor <;> linarith⟩ : ℝ) = -1 ∧
                                             (∀ s : ↥T, (cS (rho s)).val = aS + s.val) ∧
                                             (∀ s : ↥T, (s.val ≤ 0 ↔ (-1 : ℝ) ≤ (rho s : ℝ)) ∧
                                               (0 ≤ s.val ↔ (rho s : ℝ) ≤ -1)) ∧
                                             let lift : ↥T → ↥T0 := fun s => ⟨s.val, by
                                               obtain ⟨hslo, hshi⟩ := s.property
                                               constructor <;> linarith⟩
                                             let G : Circle × ↥T → E4 := fun p => H (p.1, (rho p.2 : ℝ))
                                             ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ G ∧
                                               Function.Injective G ∧
                                               (∀ p : Circle × ↥T, Function.Injective
                                                 (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) G p)) ∧
                                               (∀ p : Circle × ↥T, 0 ≤ p.2.val →
                                                 G p = iS (D (p.1, lift p.2)).val) ∧
                                               (∀ p : Circle × ↥T, p.2.val ≤ 0 →
                                                 ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rho p.2 : ℝ) ∧ G p = F (p.1, r)) ∧
                                               ∃ hmem : ∀ p : Circle × ↥T, G p ∈ K,
                                                 _root_.Topology.IsOpenEmbedding (fun p : Circle × ↥T => (⟨G p, hmem p⟩ : ↥K)) ∧
                                                 (∀ p : ↥RF, iF p.val ∉ Set.range G) ∧
                                                 (∀ p : A, F p ∈ Set.range G ↔ p.2.val ∈ (V : Set ℝ)) ∧
                                                 (∀ p : ↥RS, iS p.val ∈ Set.range G ↔ 1 - aS - eta < fS p.val)) ∧
                                   (∃ eta0F : ℝ, 0 < eta0F ∧ eta0F < aF ∧ eta0F < epsF - aF ∧
                                      let T0F : TopologicalSpace.Opens ℝ := ⟨Ioo (-eta0F) eta0F, isOpen_Ioo⟩
                                      let U0F : TopologicalSpace.Opens SF.core.carrier :=
                                        ⟨{p | |(1 - fF p) - aF| < eta0F},
                                          isOpen_lt (((continuous_const.sub fF.contMDiff.continuous).sub
                                            continuous_const).abs) continuous_const⟩
                                      ∃ DF : Diffeomorph ((𝓡 1).prod (𝓘(ℝ))) boundaryModel
                                          (Circle × ↥T0F) ↥U0F ∞,
                                        (∀ p : Circle × ↥T0F,
                                          (DF p).val = curve fF bcF (qF p.1, aF + p.2.val)) ∧
                                        (∀ p : Circle × ↥T0F, fF (DF p).val = 1 - (aF + p.2.val)) ∧
                                        (∀ p : Circle × ↥T0F, fF (DF p).val ≤ 1 - aF ↔ 0 ≤ p.2.val) ∧
                                        ∃ (etaF : ℝ) (hetaF : 0 < etaF) (hetaeta0F : etaF < eta0F),
                                          ∃ VF : TopologicalSpace.Opens ℝ, (1 : ℝ) ∈ VF ∧
                                            (VF : Set ℝ) ⊆ Ioo (0 : ℝ) 2 ∧
                                            let TF : TopologicalSpace.Opens ℝ := ⟨Ioo (-etaF) etaF, isOpen_Ioo⟩
                                            ∃ rhoF : Diffeomorph 𝓘(ℝ) 𝓘(ℝ) ↥TF ↥VF ∞,
                                              (rhoF ⟨0, by constructor <;> linarith⟩ : ℝ) = 1 ∧
                                              (∀ s : ↥TF, (cF (rhoF s)).val = aF + s.val) ∧
                                              (∀ s : ↥TF,
                                                (s.val ≤ 0 ↔ (rhoF s : ℝ) ≤ 1) ∧
                                                (0 ≤ s.val ↔ (1 : ℝ) ≤ (rhoF s : ℝ))) ∧
                                              let liftF : ↥TF → ↥T0F := fun s =>
                                                ⟨s.val, by
                                                  obtain ⟨hslo, hshi⟩ := s.property
                                                  constructor <;> linarith⟩
                                              let GF : Circle × ↥TF → E4 := fun p => H (p.1, (rhoF p.2 : ℝ))
                                              ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ GF ∧
                                                Function.Injective GF ∧
                                                (∀ p : Circle × ↥TF, Function.Injective
                                                  (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) GF p)) ∧
                                                (∀ p : Circle × ↥TF, 0 ≤ p.2.val →
                                                  GF p = iF (DF (p.1, liftF p.2)).val) ∧
                                                (∀ p : Circle × ↥TF, p.2.val ≤ 0 →
                                                  ∃ r : ↥(Set.Icc (-1 : ℝ) 1), r.val = (rhoF p.2 : ℝ) ∧
                                                    GF p = F (p.1, r)) ∧
                                                ∃ hmemF : ∀ p : Circle × ↥TF, GF p ∈ K,
                                                  _root_.Topology.IsOpenEmbedding
                                                    (fun p : Circle × ↥TF => (⟨GF p, hmemF p⟩ : ↥K)) ∧
                                                  (∀ p : ↥RS, iS p.val ∉ Set.range GF) ∧
                                                  (∀ p : A, F p ∈ Set.range GF ↔ p.2.val ∈ (VF : Set ℝ)) ∧
                                                  (∀ p : ↥RF, iF p.val ∈ Set.range GF ↔ 1 - aF - etaF < fF p.val)) ∧
                                    let Kminus : Set E4 :=
                                      iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1 / 2 : ℝ)}
                                    let Kplus : Set E4 :=
                                      iF '' RF ∪ F '' {p : A | (1 / 2 : ℝ) ≤ p.2.val}
                                    let Sigma : Type u := ULift.{u} ↥K
                                    let iSigma : Sigma → E4 := fun p => p.down.val
                                    let jF : ULift.{u} ↥RF → Sigma := fun p =>
                                      ULift.up (⟨iF p.down.val,
                                        Or.inl (Or.inl ⟨p.down.val, p.down.property, rfl⟩)⟩ : ↥K)
                                    let jS : ↥RS → Sigma := fun p =>
                                      ULift.up (⟨iS p.val,
                                        Or.inr ⟨p.val, p.property, rfl⟩⟩ : ↥K)
                                    let jA : ULift.{u} A → Sigma := fun p =>
                                      ULift.up (⟨F p.down,
                                        Or.inl (Or.inr ⟨p.down, rfl⟩)⟩ : ↥K)
                                    let Uphys : Set Sigma := {p | iSigma p ∉ Kminus}
                                    let Vphys : Set Sigma := {p | iSigma p ∉ Kplus}
                                    IsCompact K ∧
                                      IsCompact Kminus ∧ IsCompact Kplus ∧
                                      Disjoint Kminus Kplus ∧
                                      CompactSpace Sigma ∧
                                      _root_.Topology.IsEmbedding iSigma ∧
                                      _root_.Topology.IsEmbedding jF ∧
                                      _root_.Topology.IsEmbedding jS ∧
                                      _root_.Topology.IsEmbedding jA ∧
                                      (∀ p : ULift.{u} ↥RF, iSigma (jF p) = iF p.down.val) ∧
                                      (∀ p : ↥RS, iSigma (jS p) = iS p.val) ∧
                                      (∀ p : ULift.{u} A, iSigma (jA p) = F p.down) ∧
                                      IsOpen Uphys ∧ IsOpen Vphys ∧
                                      (∀ p : ULift.{u} ↥RF, jF p ∈ Uphys) ∧
                                      (∀ p : ↥RS, jS p ∈ Vphys) ∧
                                      Uphys ∪ Vphys = Set.univ ∧
                                    let AMid : Set (ULift.{u} A) :=
                                      {p | -(1 / 2 : ℝ) < p.down.2.val ∧
                                        p.down.2.val < (1 / 2 : ℝ)}
                                    let Mid0 : Type :=
                                      Circle × ↥(Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ))
                                    let Mid : Type u := ULift.{u} Mid0
                                    let toA : Mid → ULift.{u} A := fun p =>
                                      ULift.up (p.down.1,
                                        ⟨p.down.2.val,
                                          ⟨le_trans (by norm_num : (-1 : ℝ) ≤ -(1 / 2 : ℝ))
                                              p.down.2.property.1.le,
                                            le_trans p.down.2.property.2.le
                                              (by norm_num : (1 / 2 : ℝ) ≤ 1)⟩⟩)
                                    let iMid : Mid → Sigma := jA ∘ toA
                                    Uphys ∩ Vphys = jA '' AMid ∧
                                      (∀ p : Mid,
                                        iSigma (iMid p) = H (p.down.1, p.down.2.val)) ∧
                                      ∃ hMid : ∀ p : Mid, iMid p ∈ Uphys ∩ Vphys,
                                        let midSurj : Mid → ↥(Uphys ∩ Vphys) :=
                                          fun p => ⟨iMid p, hMid p⟩
                                        Continuous midSurj ∧
                                          Function.Surjective midSurj ∧
                                          ∃ x0 : ↥(Uphys ∩ Vphys),
                                            ∀ x : ↥(Uphys ∩ Vphys),
                                              Nonempty (Path x0 x)
                                   )
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, he, B, hB, hBsmooth, h0⟩ :=
    original_slice_actual_compact_sigma_physical_cover m hm h2 w
  refine ⟨Kprime, v, e, he, B, hB, hBsmooth, ?_⟩
  intro epsF epsS IF IS zeroF zeroS qF qS CF CS q N AF AS J
  rcases h0 with ⟨hJ, hJF, hJS, hJzero, hDeriv, U, hUopen, hUcenter, hUinj,
    delta, hDelta, hDeltaF, hDeltaS, h1⟩
  refine ⟨hJ, hJF, hJS, hJzero, hDeriv, U, hUopen, hUcenter, hUinj,
    delta, hDelta, hDeltaF, hDeltaS, ?_⟩
  intro Tdelta
  rcases h1 with ⟨hTcompact, hTU, hTembedding, h2rest⟩
  refine ⟨hTcompact, hTU, hTembedding, ?_⟩
  intro Adelta
  rcases h2rest with ⟨hAopen, hAcenter, hAT, hAembedding,
    V, hVopen, hVcenter, hVA, hVbij, h3⟩
  refine ⟨hAopen, hAcenter, hAT, hAembedding,
    V, hVopen, hVcenter, hVA, hVbij, ?_⟩
  intro WF WS
  rcases h3 with ⟨Vg, hVgopen, hVgcenter, hVgV, hCaptureF, hCaptureS, hVgbij,
    tau, hTau, hTauDelta, hTauF, hTauS, c, hc, hcInjective, hcBounds,
    hcSum, hcFzero, hcSzero, hcDeriv, hcFiff, hcSiff, hcFpos, hcSneg,
    cF, cS, hcF, hcS, hProfile, h4⟩
  refine ⟨Vg, hVgopen, hVgcenter, hVgV, hCaptureF, hCaptureS, hVgbij,
    tau, hTau, hTauDelta, hTauF, hTauS, c, hc, hcInjective, hcBounds,
    hcSum, hcFzero, hcSzero, hcDeriv, hcFiff, hcSiff, hcFpos, hcSneg,
    cF, cS, hcF, hcS, hProfile, ?_⟩
  intro H
  rcases h4 with ⟨hHsmooth, hHinjective, hHimmersion, h5⟩
  refine ⟨hHsmooth, hHinjective, hHimmersion, ?_⟩
  intro A F minusEndpoint plusEndpoint
  rcases h5 with ⟨hAcompact, hFsmooth, hFembedding, hFimmersion,
    hMinus, hPlus, haS, haF, hFaceS, hFaceF, hSeams⟩
  refine ⟨hAcompact, hFsmooth, hFembedding, hFimmersion,
    hMinus, hPlus, haS, haF, hFaceS, hFaceF, ?_⟩
  intro aS aF RF RS iF iS K
  rcases hSeams with ⟨hNegative, hPositive, hSigmaData⟩
  refine ⟨hNegative, hPositive, ?_⟩
  intro Kminus Kplus Sigma iSigma jF jS jA Uphys Vphys
  rcases hSigmaData with ⟨hK, hKminus, hKplus, hDisjoint, hSigmaCompact,
    hiSigma, hjF, hjS, hjA, hjFval, hjSval, hjAval,
    hUphys, hVphys, hjFU, hjSV, hCover⟩
  refine ⟨hK, hKminus, hKplus, hDisjoint, hSigmaCompact,
    hiSigma, hjF, hjS, hjA, hjFval, hjSval, hjAval,
    hUphys, hVphys, hjFU, hjSV, hCover, ?_⟩
  intro AMid Mid0 Mid toA iMid

  have hMiddleMem : ∀ a : ULift.{u} A, a ∈ AMid → jA a ∈ Uphys ∩ Vphys := by
    intro a ha
    change -(1 / 2 : ℝ) < a.down.2.val ∧ a.down.2.val < (1 / 2 : ℝ) at ha
    rcases ha with ⟨haLow, haHigh⟩
    constructor
    · change F a.down ∉ Kminus
      intro hx
      change F a.down ∈ iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1 / 2 : ℝ)} at hx
      rcases hx with hs | hb
      · rcases hs with ⟨s, _, hEq⟩
        have hr : a.down.2.val = -1 := ((hFaceS a.down.1 a.down.2 s).mp hEq.symm).1
        rw [hr] at haLow
        norm_num at haLow
      · rcases hb with ⟨b, hb, hEq⟩
        have hba : b = a.down := hFembedding.injective hEq
        subst b
        change a.down.2.val ≤ -(1 / 2 : ℝ) at hb
        exact (not_lt_of_ge hb) haLow
    · change F a.down ∉ Kplus
      intro hx
      change F a.down ∈ iF '' RF ∪ F '' {p : A | (1 / 2 : ℝ) ≤ p.2.val} at hx
      rcases hx with hf | hb
      · rcases hf with ⟨f, _, hEq⟩
        have hr : a.down.2.val = 1 := ((hFaceF a.down.1 a.down.2 f).mp hEq.symm).1
        rw [hr] at haHigh
        norm_num at haHigh
      · rcases hb with ⟨b, hb, hEq⟩
        have hba : b = a.down := hFembedding.injective hEq
        subst b
        change (1 / 2 : ℝ) ≤ a.down.2.val at hb
        exact (not_lt_of_ge hb) haHigh
  have hOverlap : Uphys ∩ Vphys = jA '' AMid := by
    ext x
    constructor
    · intro hx
      have hxU : iSigma x ∉ Kminus := hx.1
      have hxV : iSigma x ∉ Kplus := hx.2
      have hxK : iSigma x ∈ K := x.down.property
      change iSigma x ∈ (iF '' RF ∪ Set.range F) ∪ iS '' RS at hxK
      rcases hxK with (hf | hAnn) | hs
      · exact False.elim (hxV (Or.inl hf))
      · rcases hAnn with ⟨a, haEq⟩
        have haLow : -(1 / 2 : ℝ) < a.2.val := by
          apply lt_of_not_ge
          intro hle
          exact hxU (Or.inr ⟨a, hle, haEq⟩)
        have haHigh : a.2.val < (1 / 2 : ℝ) := by
          apply lt_of_not_ge
          intro hle
          exact hxV (Or.inr ⟨a, hle, haEq⟩)
        refine ⟨ULift.up a, ⟨haLow, haHigh⟩, ?_⟩
        apply hiSigma.injective
        exact (hjAval (ULift.up a)).trans haEq
      · exact False.elim (hxU (Or.inl hs))
    · rintro ⟨a, ha, rfl⟩
      exact hMiddleMem a ha
  have hMidValue : ∀ p : Mid,
      iSigma (iMid p) = H (p.down.1, p.down.2.val) := by
    intro p
    rfl
  have hMid : ∀ p : Mid, iMid p ∈ Uphys ∩ Vphys := by
    intro p
    apply hMiddleMem (toA p)
    exact p.down.2.property
  refine ⟨hOverlap, hMidValue, hMid, ?_⟩
  intro midSurj
  have hToA : Continuous toA := by
    have hd : Continuous (ULift.down : Mid → Mid0) := continuous_uliftDown
    have hz : Continuous (fun p : Mid => p.down.1) := hd.fst
    have hr : Continuous (fun p : Mid => p.down.2.val) := hd.snd.subtype_val
    have hri : Continuous (fun p : Mid => (toA p).down.2) :=
      hr.subtype_mk (fun p => (toA p).down.2.property)
    have hpair : Continuous (fun p : Mid => (toA p).down) := hz.prodMk hri
    exact continuous_uliftUp.comp hpair
  have hiMidContinuous : Continuous iMid := hjA.continuous.comp hToA
  have hMidContinuous : Continuous midSurj := hiMidContinuous.subtype_mk hMid
  have hSurj : Function.Surjective midSurj := by
    intro x
    have hx : x.val ∈ jA '' AMid := by
      rw [← hOverlap]
      exact x.property
    rcases hx with ⟨a, ha, haEq⟩
    let p : Mid := ULift.up (a.down.1, ⟨a.down.2.val, ha⟩)
    have htoA : toA p = a := by
      apply ULift.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        rfl
    refine ⟨p, ?_⟩
    apply Subtype.ext
    change jA (toA p) = x.val
    rw [htoA]
    exact haEq
  refine ⟨hMidContinuous, hSurj, ?_⟩
  have hIoo : IsPathConnected (Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) :=
    (convex_Ioo (𝕜 := ℝ) _ _).isPathConnected ⟨0, by norm_num⟩
  let : PathConnectedSpace ↥(Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.mp hIoo
  let : PathConnectedSpace Mid0 := by
    change PathConnectedSpace
      (Circle × ↥(Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ)))
    infer_instance
  let : PathConnectedSpace Mid := by
    change PathConnectedSpace (ULift.{u} Mid0)
    exact ULift.up_surjective.pathConnectedSpace continuous_uliftUp
  let b : Mid := ULift.up
    ((1 : Circle), (⟨0, by norm_num⟩ : ↥(Set.Ioo (-(1 / 2 : ℝ)) (1 / 2 : ℝ))))
  refine ⟨midSurj b, ?_⟩
  intro x
  rcases hSurj x with ⟨s, rfl⟩
  exact ⟨(PathConnectedSpace.somePath b s).map hMidContinuous⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualSigmaOverlapPath
