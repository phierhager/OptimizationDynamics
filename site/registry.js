"use strict";
const inputs = ["query", "classification", "status", "confidence", "citation"].map(id => document.getElementById(id));
function filterResults() {
  const [query, classification, status, confidence, citation] = inputs.map(input => input.value.toLocaleLowerCase().trim());
  const terms = query.split(/\s+/).filter(Boolean);
  let count = 0;
  for (const result of document.querySelectorAll("[data-result]")) {
    const text = result.textContent.toLocaleLowerCase();
    result.hidden = !terms.every(term => text.includes(term)) ||
      (classification !== "" && result.dataset.classification !== classification) ||
      (status !== "" && result.dataset.status !== status) ||
      (confidence !== "" && result.dataset.confidence !== confidence) ||
      (citation !== "" && result.dataset.citation !== citation);
    if (!result.hidden) count++;
  }
  document.getElementById("count").textContent = `${count} results`;
}
for (const input of inputs) input.addEventListener("input", filterResults);
const parameters = new URLSearchParams(location.search);
for (const input of inputs) input.value = parameters.get(input.id) || "";
filterResults();
