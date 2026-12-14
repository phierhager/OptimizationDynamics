"use strict";

const form = document.querySelector("#filters");
const results = [...document.querySelectorAll(".result")];
const count = document.querySelector("#result-count");
const dimensions = ["problem", "algorithm", "mode"];
const query = new URLSearchParams(location.search);

for (const name of dimensions) {
  const field = form.elements.namedItem(name);
  if ([...field.options].some(option => option.value === query.get(name))) {
    field.value = query.get(name);
  }
}

function filterResults() {
  const search = form.elements.namedItem("search").value.trim().toLowerCase();
  let visible = 0;
  for (const result of results) {
    const matchesDimensions = dimensions.every(name => {
      const requested = form.elements.namedItem(name).value;
      return requested === "" || result.dataset[name] === requested;
    });
    result.hidden = !matchesDimensions || !result.textContent.toLowerCase().includes(search);
    if (!result.hidden) visible += 1;
  }
  count.textContent = `${visible} of ${results.length} results`;
}

form.hidden = false;
form.addEventListener("input", filterResults);
form.addEventListener("submit", event => event.preventDefault());
filterResults();
