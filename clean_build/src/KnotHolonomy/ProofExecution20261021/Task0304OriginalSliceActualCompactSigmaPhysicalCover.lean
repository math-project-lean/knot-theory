import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceGloballyCapturedUnionBothSeams
import KnotHolonomy.Geometry.SurfaceRegularSublevelAtlas
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Maps.Basic

noncomputable section
open scoped Manifold ContDiff _root_.Topology
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000
universe u

namespace KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualCompactSigmaPhysicalCover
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

theorem original_slice_actual_compact_sigma_physical_cover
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
                                      Uphys ∪ Vphys = Set.univ
                                   )
    : Prop) := by
  classical
  intro SF FF fF bcF fS bcS
  obtain ⟨Kprime, v, e, he, B, hB, hBsmooth, h0⟩ :=
    original_slice_globally_captured_union_both_seams m hm h2 w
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
  rcases hSeams with ⟨hNegative, hPositive⟩
  refine ⟨hNegative, hPositive, ?_⟩
  intro Kminus Kplus Sigma iSigma jF jS jA Uphys Vphys

  have hiF : _root_.Topology.IsEmbedding iF := by
    change _root_.Topology.IsEmbedding
      ((Subtype.val : S3 → E4) ∘ (FF.embedding : SF.core.carrier → S3))
    exact _root_.Topology.IsEmbedding.subtypeVal.comp FF.embedding.isEmbedding
  have hiS : _root_.Topology.IsEmbedding iS := v.embedding.isEmbedding
  have hRF : IsCompact RF := sublevel_isCompact fF (1 - aF)
  have hRS : IsCompact RS := sublevel_isCompact fS (1 - aS)
  have hImageF : IsCompact (iF '' RF) := hRF.image hiF.continuous
  have hImageS : IsCompact (iS '' RS) := hRS.image hiS.continuous
  have hRangeF : IsCompact (Set.range F) := by
    simpa only [Set.image_univ] using hAcompact.image hFembedding.continuous
  have hK : IsCompact K := (hImageF.union hRangeF).union hImageS
  have hLowClosed : IsClosed {p : A | p.2.val ≤ -(1 / 2 : ℝ)} :=
    isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const
  have hHighClosed : IsClosed {p : A | (1 / 2 : ℝ) ≤ p.2.val} :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)
  have hLowCompact : IsCompact {p : A | p.2.val ≤ -(1 / 2 : ℝ)} := by
    simpa only [Set.univ_inter] using hAcompact.inter_right hLowClosed
  have hHighCompact : IsCompact {p : A | (1 / 2 : ℝ) ≤ p.2.val} := by
    simpa only [Set.univ_inter] using hAcompact.inter_right hHighClosed
  have hKminus : IsCompact Kminus :=
    hImageS.union (hLowCompact.image hFembedding.continuous)
  have hKplus : IsCompact Kplus :=
    hImageF.union (hHighCompact.image hFembedding.continuous)
  have hRetained : Disjoint (iF '' RF) (iS '' RS) :=
    original_retained_surface_images_disjoint SF w.surface
      (barePhysicalBoundaryRepresentative m hm) Kprime FF v aF aS haF haS
  have hDisjoint : Disjoint Kminus Kplus := by
    apply Set.disjoint_left.2
    intro x hxminus hxplus
    change x ∈ iS '' RS ∪ F '' {p : A | p.2.val ≤ -(1 / 2 : ℝ)} at hxminus
    change x ∈ iF '' RF ∪ F '' {p : A | (1 / 2 : ℝ) ≤ p.2.val} at hxplus
    rcases hxminus with hs | ha
    · rcases hs with ⟨s, hs, rfl⟩
      rcases hxplus with hf | hb
      · exact Set.disjoint_left.1 hRetained hf ⟨s, hs, rfl⟩
      · rcases hb with ⟨b, hb, hEq⟩
        change (1 / 2 : ℝ) ≤ b.2.val at hb
        have hr : b.2.val = -1 := ((hFaceS b.1 b.2 s).mp hEq).1
        rw [hr] at hb
        norm_num at hb
    · rcases ha with ⟨a, ha, rfl⟩
      change a.2.val ≤ -(1 / 2 : ℝ) at ha
      rcases hxplus with hf | hb
      · rcases hf with ⟨f, hf, hEq⟩
        have hr : a.2.val = 1 := ((hFaceF a.1 a.2 f).mp hEq.symm).1
        rw [hr] at ha
        norm_num at ha
      · rcases hb with ⟨b, hb, hEq⟩
        have hba : b = a := hFembedding.injective hEq
        subst b
        change (1 / 2 : ℝ) ≤ a.2.val at hb
        have hBad : (1 / 2 : ℝ) ≤ -(1 / 2 : ℝ) := hb.trans ha
        norm_num at hBad
  have hSigmaCompact : CompactSpace Sigma := by
    let : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
    change CompactSpace (ULift.{u} ↥K)
    infer_instance
  have hiSigma : _root_.Topology.IsEmbedding iSigma := by
    change _root_.Topology.IsEmbedding
      ((Subtype.val : ↥K → E4) ∘ (ULift.down : ULift.{u} ↥K → ↥K))
    exact _root_.Topology.IsEmbedding.subtypeVal.comp
      _root_.Topology.IsEmbedding.uliftDown
  have hjF : _root_.Topology.IsEmbedding jF := by
    apply hiSigma.of_comp_iff.mp
    change _root_.Topology.IsEmbedding
      ((iF ∘ (Subtype.val : ↥RF → SF.core.carrier)) ∘
        (ULift.down : ULift.{u} ↥RF → ↥RF))
    exact (hiF.comp _root_.Topology.IsEmbedding.subtypeVal).comp
      _root_.Topology.IsEmbedding.uliftDown
  have hjS : _root_.Topology.IsEmbedding jS := by
    apply hiSigma.of_comp_iff.mp
    change _root_.Topology.IsEmbedding
      (iS ∘ (Subtype.val : ↥RS → w.surface.core.carrier))
    exact hiS.comp _root_.Topology.IsEmbedding.subtypeVal
  have hjA : _root_.Topology.IsEmbedding jA := by
    apply hiSigma.of_comp_iff.mp
    change _root_.Topology.IsEmbedding (F ∘ (ULift.down : ULift.{u} A → A))
    exact hFembedding.comp _root_.Topology.IsEmbedding.uliftDown
  have hUphys : IsOpen Uphys := by
    change IsOpen (iSigma ⁻¹' Kminusᶜ)
    exact hKminus.isClosed.isOpen_compl.preimage hiSigma.continuous
  have hVphys : IsOpen Vphys := by
    change IsOpen (iSigma ⁻¹' Kplusᶜ)
    exact hKplus.isClosed.isOpen_compl.preimage hiSigma.continuous
  have hjFU : ∀ p : ULift.{u} ↥RF, jF p ∈ Uphys := by
    intro p
    change iF p.down.val ∉ Kminus
    intro hp
    exact Set.disjoint_left.1 hDisjoint hp (Or.inl ⟨p.down.val, p.down.property, rfl⟩)
  have hjSV : ∀ p : ↥RS, jS p ∈ Vphys := by
    intro p
    change iS p.val ∉ Kplus
    intro hp
    exact Set.disjoint_left.1 hDisjoint (Or.inl ⟨p.val, p.property, rfl⟩) hp
  have hCover : Uphys ∪ Vphys = Set.univ := by
    ext p
    constructor
    · intro _
      trivial
    · intro _
      change iSigma p ∉ Kminus ∨ iSigma p ∉ Kplus
      by_cases hp : iSigma p ∈ Kminus
      · exact Or.inr (fun hq => Set.disjoint_left.1 hDisjoint hp hq)
      · exact Or.inl hp
  exact ⟨hK, hKminus, hKplus, hDisjoint, hSigmaCompact, hiSigma,
    hjF, hjS, hjA, (fun _ => rfl), (fun _ => rfl), (fun _ => rfl),
    hUphys, hVphys, hjFU, hjSV, hCover⟩

end KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceActualCompactSigmaPhysicalCover
